import Dec27IDGridBounds
import Dec27CRGreedyLift
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Selecting a prime away from the Newton divisor and lifting the two residual cubes. -/
namespace ThreeCubesResearch.CubeFactor.Grid

variable {p : ℕ} {n r d : ℤ}

theorem small_nonzero {a : ℤ} (ha : a≠0) (h : a.natAbs<p) :
    (a:ZMod p)≠0 := by
  intro he
  have hd : (p:ℤ)∣a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  have h' : p∣a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_le_of_lt h) (Nat.le_of_dvd (by omega) h')

theorem select_divisor (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hp : p.Prime) (hp₀ : 126<p) (N : ℕ) :
    ∃ x d r : ℤ, (N:ℤ)<d ∧ Large n x d r ∧ (d:ZMod p)=1 ∧ (r:ZMod p)=(n:ZMod p) ∧ n ∣ 3*x := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb,h⟩ := family hn ha
  have hu : (126:ZMod p) ≠ 0 := by
    simpa using small_nonzero (p:=p) (a:=126) (by decide) (by simpa using hp₀)
  have h3 : (3:ZMod p) ≠ 0 := by
    simpa using small_nonzero (p:=p) (a:=3) (by decide) (by norm_num;omega)
  let u : ZMod p := -b / 126
  let t := (u.val:ℤ) + (p:ℤ)*(N+1)
  have ht : (N:ℤ)<t := by
    have hp1 : 1 ≤ (p:ℤ) := by omega
    have ht1 := le_mul_of_one_le_left (by positivity : 0≤(N:ℤ)+1) hp1
    unfold t
    omega
  let m := b+126*t
  have hm : (m:ZMod p)=0 := by
    have he : (t:ZMod p)=u := by simp [t]
    unfold m
    push_cast
    rw [he]
    unfold u
    rw [mul_div_cancel₀ _ hu]
    ring
  obtain ⟨v,r,hv,hd,he⟩ := h t (by omega)
  have hv0 : (v:ZMod p)=0 := by
    have eq := congrArg (fun a : ℤ => (a:ZMod p)) hv
    change ((n*m:ℤ):ZMod p)=((3*v:ℤ):ZMod p) at eq
    simp [hm,h3] at eq
    exact eq
  have hs : (seed n m:ZMod p)=0 := by simp [seed,hm]
  have hx : (leading (seed n m) v:ZMod p)=0 := by simp [leading,hv0]
  have hf : (factor (seed n m):ZMod p)=1 := by
    obtain ⟨c,hc⟩ := factor_unit (seed n m)
    simp [hc,hs]
  refine ⟨leading (seed n m) v,factor (seed n m),r,?_,he,hf,?_,?_⟩
  · apply lt_trans _ hd
    omega
  swap
  · refine ⟨m * expandRoot (seed n m) * P (grown (seed n m)),?_⟩
    have hv' : n*m=3*v := hv
    unfold leading
    linear_combination -(expandRoot (seed n m) * P (grown (seed n m)))*hv'
  have eq : n=leading (seed n m) v^3+factor (seed n m)^3*r := he.identity
  have hh := congrArg (fun a : ℤ => (a:ZMod p)) eq
  simpa [hx,hf] using hh.symm

theorem select (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hp : p.Prime) (hp₀ : 126<p) (N : ℕ) :
    ∃ x d r : ℤ, (N:ℤ)<d ∧ Large n x d r ∧ (d:ZMod p)=1 ∧ (r:ZMod p)=(n:ZMod p) := by
  obtain ⟨x,d,r,hd,hL,hf,hr,_⟩ := select_divisor hn ha hp hp₀ N
  exact ⟨x,d,r,hd,hL,hf,hr⟩

theorem two {k : ℕ} (hp : p.Prime) (hi : p%3=2)
    (hr : (r:ZMod p)≠0) (hd : 0<d) (hk : 0<k) (u v : ℤ) :
    let P := (p:ℤ)^k
    ∃ a b t : ℤ, r=a^3+b^3+P^5*t ∧ (t:ZMod p)≠0 ∧
      |d*a-u|≤d*P^3 ∧ |d*b-v|≤d*P^3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P := (p:ℤ)^k
  have hP : 0<P := pow_pos (by exact_mod_cast hp.pos) _
  have block (i : ℕ) : (p:ℤ)^(i*k)=P^i := by rw [Nat.mul_comm,pow_mul]
  obtain ⟨a,l,ha,hl,hs⟩ := CubicReturn.Greedy.lift hi
    (a:=1) (by simp) hr (by omega : 0<3*k) hd u
  obtain ⟨b,t,hb,ht,ht'⟩ := CubicReturn.Greedy.lift hi
    (a:=1) (by simp) hl (by omega : 0<2*k) (mul_pos hd hP) v
  simp only [one_mul,block] at ha hb hs ht'
  refine ⟨a,P*b,t,?_,ht,hs,?_⟩
  · rw [ha,hb]
    ring
  · rw [← mul_assoc]
    exact ht'.trans_eq (by ring)

theorem prime (n : ℤ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ N<p ∧ 126<p ∧ n.natAbs<p := by
  obtain ⟨p,h,hp,hr⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max (max N 126) n.natAbs)
    (by decide : (3:ℕ)≠0) (by exact ⟨-1,1,by norm_num⟩ : IsCoprime (2:ℤ) (3:ℕ))
  unfold Int.ModEq at hr
  exact ⟨p,hp,by omega,by omega,by omega,by omega⟩

#print axioms small_nonzero
#print axioms select_divisor
#print axioms select
#print axioms two
#print axioms prime

end ThreeCubesResearch.CubeFactor.Grid
