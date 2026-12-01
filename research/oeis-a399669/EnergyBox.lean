import Mathlib

namespace A399669.Energy
open Finset

/-- A half-open cube, used for counting triples of candidate primes. -/
def box (N : ℕ) := range N ×ˢ (range N ×ˢ range N)

lemma mem_box {N : ℕ} {t : ℕ×ℕ×ℕ} : t∈box N ↔ t.1<N ∧ t.2.1<N ∧ t.2.2<N := by
  simp [box]

lemma card_box (N : ℕ) : (box N).card=N^3 := by simp [box];ring

def residues (d : ℕ) (t : ℕ×ℕ×ℕ) : ZMod d×ZMod d×ZMod d := (t.1,t.2.1,t.2.2)

noncomputable def boxCells (d N : ℕ) (S : Finset (ZMod d×ZMod d×ZMod d)) :=
  (box N).filter fun t => residues d t ∈ S

private lemma split_nat {d k : ℕ} [NeZero d] {x : ℕ} (hx : x<k*d) :
    x/d<k := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne d))).2 hx

private lemma join_nat {d k u : ℕ} [NeZero d] (hu : u<k) (r : ZMod d) :
    u*d+r.val<k*d := by
  have hr := ZMod.val_lt r
  calc
    _ < u*d+d := Nat.add_lt_add_left hr _
    _ = (u+1)*d := by ring
    _ ≤ k*d := Nat.mul_le_mul_right d hu

/-- Each residue triple occurs exactly k³ times in a cube of side kd. -/
theorem complete_box (k d : ℕ) [NeZero d] (S : Finset (ZMod d×ZMod d×ZMod d)) :
    (boxCells d (k*d) S).card=k^3*S.card := by
  classical
  let tile (t : ℕ×ℕ×ℕ) := (t.1/d,t.2.1/d,t.2.2/d)
  let point (u : ℕ×ℕ×ℕ) (r : ZMod d×ZMod d×ZMod d) :=
    (u.1*d+r.1.val,u.2.1*d+r.2.1.val,u.2.2*d+r.2.2.val)
  have hind (u : ℕ) (r : ZMod d) : (u*d+r.val)/d=u := by
    rw [Nat.mul_comm u d,Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne d)),Nat.div_eq_of_lt (ZMod.val_lt r),Nat.add_zero]
  have hres (u : ℕ) (r : ZMod d) : ((u*d+r.val:ℕ):ZMod d)=r := by simp
  have hrecon (x : ℕ) : (x/d)*d+(x:ZMod d).val=x := by
    rw [ZMod.val_natCast,Nat.mul_comm (x/d),Nat.div_add_mod]
  have hinv (t : ℕ×ℕ×ℕ) : point (tile t) (residues d t)=t := by
    rcases t with ⟨x,y,z⟩
    exact Prod.ext (hrecon x) (Prod.ext (hrecon y) (hrecon z))
  rw [←card_box k,←Finset.card_product]
  apply Finset.card_bij (i:=fun t _ => (tile t,residues d t))
  · intro t ht
    obtain ⟨hbox,hS⟩ := Finset.mem_filter.1 ht
    obtain ⟨hx,hy,hz⟩ := mem_box.1 hbox
    exact Finset.mem_product.2 ⟨mem_box.2 ⟨split_nat hx,split_nat hy,split_nat hz⟩,hS⟩
  · intro t ht t' ht' he
    exact (hinv t).symm.trans ((congrArg (fun z => point z.1 z.2) he).trans (hinv t'))
  · rintro ⟨u,r⟩ hr
    obtain ⟨hu,hS⟩ := Finset.mem_product.1 hr
    obtain ⟨hx,hy,hz⟩ := mem_box.1 hu
    have hc : residues d (point u r)=r := by rcases r with ⟨rx,ry,rz⟩;simp [residues,point,hres]
    have hh : tile (point u r)=u := by rcases u with ⟨ux,uy,uz⟩;simp [tile,point,hind]
    exact ⟨point u r,Finset.mem_filter.2 ⟨mem_box.2 ⟨join_nat hx _,join_nat hy _,join_nat hz _⟩,by rw [hc];exact hS⟩,
      Prod.ext hh hc⟩

/-- Uniform error bound for an arbitrary union of residue classes in a three-dimensional cube. -/
theorem box_error (N d : ℕ) [NeZero d] (S : Finset (ZMod d×ZMod d×ZMod d)) :
    |((boxCells d N S).card:ℝ)-(S.card:ℝ)/(d:ℝ)^3*(N:ℝ)^3| ≤ 3*d*(N:ℝ)^2 := by
  classical
  let k := N/d
  let M := k*d
  have hM : M≤N := Nat.div_mul_le_self N d
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hM' : N<M+d := by
    have := Nat.mod_lt N hd
    have := Nat.div_add_mod N d
    dsimp [M,k];rw [Nat.mul_comm (N/d) d];omega
  have hs : box M ⊆ box N := by
    intro t ht
    obtain ⟨hx,hy,hz⟩ := mem_box.1 ht
    exact mem_box.2 ⟨hx.trans_le hM,hy.trans_le hM,hz.trans_le hM⟩
  have hi : boxCells d M S ⊆ boxCells d N S :=
    Finset.filter_subset_filter _ hs
  have hj : boxCells d N S \ boxCells d M S ⊆ box N \ box M := by
    intro t ht
    obtain ⟨hn,hm⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨hn,hr⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_sdiff.2 ⟨hn,fun hm' => hm (Finset.mem_filter.2 ⟨hm',hr⟩)⟩
  have hj' := Finset.card_le_card hj
  rw [Finset.card_sdiff_of_subset hi,Finset.card_sdiff_of_subset hs,card_box,card_box] at hj'
  have hcount := Finset.card_le_card hi
  have hMC : ((boxCells d M S).card:ℝ)=(S.card:ℝ)/(d:ℝ)^3*(M:ℝ)^3 := by
    dsimp [M]
    rw [complete_box]
    push_cast
    field_simp
  have hsc : S.card≤d^3 := by
    have h := Finset.card_le_univ S
    simpa only [Fintype.card_prod,ZMod.card,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h
  let density := (S.card:ℝ)/(d:ℝ)^3
  have hd0 : 0≤density := by dsimp [density];positivity
  have hd1 : density≤1 := by
    dsimp [density]
    rw [div_le_one₀ (by positivity)]
    exact_mod_cast hsc
  have hMr : (M:ℝ)≤N := by exact_mod_cast hM
  have hMr' : (N:ℝ)≤M+d := by exact_mod_cast hM'.le
  have hpow : (M:ℝ)^3≤(N:ℝ)^3 := by gcongr
  have hgap : (N:ℝ)^3-(M:ℝ)^3 ≤ 3*d*(N:ℝ)^2 := by
    calc
      _ = ((N:ℝ)-M)*(N^2+N*M+M^2) := by ring
      _ ≤ (d:ℝ)*(N^2+N*N+N^2) := by gcongr;linarith
      _ = _ := by ring
  have hbounds : (boxCells d N S).card ≤ (boxCells d M S).card+(N^3-M^3) := by omega
  have hupper : ((boxCells d N S).card:ℝ) ≤ (boxCells d M S).card + ((N:ℝ)^3-(M:ℝ)^3) := by
    have h : (boxCells d N S).card+M^3 ≤ (boxCells d M S).card+N^3 := by
      have : M^3≤N^3 := by gcongr
      omega
    have hr : ((boxCells d N S).card:ℝ)+(M:ℝ)^3 ≤ (boxCells d M S).card+(N:ℝ)^3 := by exact_mod_cast h
    linarith
  have hlower : ((boxCells d M S).card:ℝ) ≤ (boxCells d N S).card := by exact_mod_cast hcount
  change ((boxCells d M S).card:ℝ)=density*(M:ℝ)^3 at hMC
  change |_-density*(N:ℝ)^3|≤_
  apply abs_le.2
  constructor
  · nlinarith only [hlower,hMC,hgap,mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hpow)]
  · nlinarith only [hupper,hMC,hgap,mul_nonneg hd0 (sub_nonneg.2 hpow)]

end A399669.Energy
#print axioms A399669.Energy.complete_box
#print axioms A399669.Energy.box_error
