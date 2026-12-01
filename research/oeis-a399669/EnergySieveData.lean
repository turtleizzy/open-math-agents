import EnergyCells
import EnergyBox
import EnergySieveBound

namespace A399669.Energy
open Finset

noncomputable def rho : ArithmeticFunction ℝ :=
  ⟨fun d => (zeroCount d:ℝ)/(d:ℝ)^3,by simp⟩

lemma rho_mul : rho.IsMultiplicative := by
  constructor
  · have ht : zeroCount 1=1 := by
      rw [zeroCount_eq_card_filter]
      have : ∀ t : Triple (ZMod 1),form t=0 := fun _ => Subsingleton.elim ..
      simp [this]
    simp [rho,ht]
  · intro m n h
    change (zeroCount (m*n):ℝ)/((m*n:ℕ):ℝ)^3=_
    rw [zeroCount_mul h]
    change ((zeroCount m*zeroCount n:ℕ):ℝ)/((m*n:ℕ):ℝ)^3=
      ((zeroCount m:ℝ)/(m:ℝ)^3)*((zeroCount n:ℝ)/(n:ℝ)^3)
    push_cast
    rw [mul_pow,mul_div_mul_comm]

private lemma rho_prime {p : ℕ} (hp : p.Prime) : 0<rho p ∧ rho p<1 := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let S := Finset.univ.filter fun t : Triple (ZMod p) => form t=0
  have hz : (0,0,0)∈S := Finset.mem_filter.2 ⟨mem_univ _,by simp [form]⟩
  have ho : (1,1,1)∉S := by
    have : Fact p.Prime := ⟨hp⟩
    simp [S,form]
  have hlt : S.card < p^3 := by
    have hs : S ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨_,Finset.mem_univ _,ho⟩
    simpa [pow_succ,Nat.mul_assoc] using Finset.card_lt_card hs
  have hpos := Finset.card_pos.2 ⟨_,hz⟩
  change 0<(zeroCount p:ℝ)/(p:ℝ)^3 ∧ (zeroCount p:ℝ)/(p:ℝ)^3<1
  rw [zeroCount_eq_card_filter]
  change 0<(S.card:ℝ)/(p:ℝ)^3 ∧ (S.card:ℝ)/(p:ℝ)^3<1
  have hp0 := hp.pos
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by exact_mod_cast hlt)⟩

/-- The added multiple of P keeps the fourth linear form nonnegative throughout
the cube while preserving its value modulo every divisor of P. -/
def code (N P : ℕ) (t : Triple ℕ) :=
  t.1*t.2.1*t.2.2*(t.1+t.2.1+(N+1)*P-t.2.2)

noncomputable def sieve (N P : ℕ) (hs : Squarefree P) : BoundingSieve where
  support := (box N).image (code N P)
  prodPrimes := P
  prodPrimes_squarefree := hs
  weights n := ((box N).filter fun t => code N P t=n).card
  weights_nonneg _ := by positivity
  totalMass := (N:ℝ)^3
  nu := rho
  nu_mult := rho_mul
  nu_pos_of_prime _ hp _ := (rho_prime hp).1
  nu_lt_one_of_prime _ hp _ := (rho_prime hp).2

private lemma code_cast {N P d : ℕ} (hP : 0<P) (hd : d ∣ P) {t : Triple ℕ} (ht : t∈box N) :
    (code N P t:ZMod d)=form (residues d t) := by
  have hN : N+1≤(N+1)*P := Nat.le_mul_of_pos_right _ hP
  have h3 := (mem_box.1 ht).2.2
  have hl : t.2.2≤t.1+t.2.1+(N+1)*P := by omega
  simp [code,Nat.cast_sub hl,form,residues,(ZMod.natCast_eq_zero_iff ..).2 hd]

private lemma fiber_count (N P : ℕ) (F : ℕ → Prop) [DecidablePred F] :
    (∑ c∈(box N).image (code N P),if F c then ((box N).filter fun t => code N P t=c).card else 0)=
      ((box N).filter fun t => F (code N P t)).card := by
  rw [←sum_filter,Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext t
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩

theorem sieve_rem (N P d : ℕ) (hs : Squarefree P) (hdP : d ∣ P) :
    |(sieve N P hs).rem d| ≤ 3*d*(N:ℝ)^2 := by
  classical
  have hP : 0<P := Nat.pos_of_ne_zero hs.ne_zero
  let : NeZero d := ⟨fun h => hs.ne_zero (by simpa [h] using hdP)⟩
  let S := Finset.univ.filter fun t : Triple (ZMod d) => form t=0
  have he : ((box N).filter fun t => d ∣ code N P t)=boxCells d N S := by
    ext t
    simp only [boxCells,S,mem_filter,mem_univ,true_and]
    exact and_congr_right fun ht => ((ZMod.natCast_eq_zero_iff ..).symm.trans (by rw [code_cast hP hdP ht]))
  have hsum : (sieve N P hs).multSum d=((boxCells d N S).card:ℝ) := by
    unfold BoundingSieve.multSum
    change (∑ n∈(box N).image (code N P),if d∣n then (((box N).filter fun t => code N P t=n).card:ℝ) else 0)=_
    rw [←he,←fiber_count N P (fun n => d∣n)]
    push_cast
    rfl
  unfold BoundingSieve.rem
  rw [hsum]
  change |((boxCells d N S).card:ℝ)-(zeroCount d:ℝ)/(d:ℝ)^3*(N:ℝ)^3|≤_
  rw [zeroCount_eq_card_filter]
  exact box_error N d S

theorem sieve_sifted (N P : ℕ) (hs : Squarefree P) :
    (sieve N P hs).siftedSum=(((box N).filter fun t => P.Coprime (code N P t)).card:ℝ) := by
  unfold BoundingSieve.siftedSum
  change (∑ n∈(box N).image (code N P),if P.Coprime n then (((box N).filter fun t => code N P t=n).card:ℝ) else 0)=_
  rw [←fiber_count N P (fun n => P.Coprime n)]
  push_cast
  rfl

end A399669.Energy
#print axioms A399669.Energy.sieve_rem
#print axioms A399669.Energy.sieve_sifted
