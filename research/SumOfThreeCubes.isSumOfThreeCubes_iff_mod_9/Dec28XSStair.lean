import Dec28XSFiniteTest
import Dec28XSFixed

/-!
Two successive scalar lifts give a family of short rows for all odd inputs.
The uncontrolled initial segment grows much more slowly than the final surplus.
-/
namespace ThreeCubesResearch.XS.Sparse

open Finset Branch

theorem sample_kept {a : ℤ} {j k : ℕ} (ha : |a|≤2^k) (hj : k+2≤j) :
    (sample a).val j=a := by
  have h := center_spec a (pow_pos (by decide : (0:ℤ)<2) j)
  have p := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hj
  rw [pow_add] at p
  have pos := pow_pos (by decide : (0:ℤ)<2) k
  exact (sub_eq_zero.mp (Exchange.divisibility h.2.dvd
    ((abs_sub _ _).trans_lt (by have := h.1; omega)))).symm

theorem sample_scaled {a : ℤ} {j k : ℕ} (ha : (2:ℤ)^k∣a) (hj : k≤j) :
    (2:ℤ)^(j+2*k) ∣ (sample a).val j^3-a^3 := by
  have e : (2:ℤ)^j∣(sample a).val j-a :=
    (center_spec a (pow_pos (by decide : (0:ℤ)<2) j)).2.symm.dvd
  obtain ⟨u,hu⟩ : (2:ℤ)^k∣(sample a).val j :=
    by simpa using dvd_add (dvd_trans (pow_dvd_pow (2:ℤ) hj) e) ha
  obtain ⟨v,hv⟩ := ha
  obtain ⟨s,hs⟩ := e
  refine ⟨s*(u^2+u*v+v^2),?_⟩
  rw [pow_add,Nat.mul_comm 2 k,pow_mul,hu,hv]
  rw [hu,hv] at hs
  linear_combination (2^k:ℤ)^2*(u^2+u*v+v^2)*hs

theorem stair_data {n : ℤ} (hn : (n:ZMod 2)≠0) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (L : ℕ) :
    ∃ x y z : ℤ, |x|≤2^(3*b) ∧ |y|≤2^(3*a+b) ∧ (2:ℤ)^b∣y ∧ (2:ℤ)^(a+b)∣z ∧
      (2:ℤ)^(L+2*(a+b)) ∣ x^3+y^3+z^3-n := by
  obtain ⟨x,w,e1,hw,hx⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=3*b)
    (by decide) (by decide) hn (by omega) (by decide : (0:ℤ)<1) 0
  obtain ⟨d,v,e2,hv,hd⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=3*a)
    (by decide) (by decide) hw (by omega) (by decide : (0:ℤ)<1) 0
  obtain ⟨u,t,e3,_,_⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=L+1)
    (by decide) (by decide) hv (by omega) (by decide : (0:ℤ)<1) 0
  norm_num at e1 e2 e3 hx hd
  refine ⟨x,2^b*d,2^(a+b)*u,hx,?_,dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
  · rw [abs_mul,abs_of_pos (pow_pos (by decide : (0:ℤ)<2) _),Nat.add_comm,pow_add]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  · refine dvd_trans (pow_dvd_pow (2:ℤ) (show L+2*(a+b)≤3*b+(3*a+(L+1)) by omega)) ?_
    refine ⟨-t,?_⟩
    rw [e1,e2,e3,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm b 3,
      Nat.mul_comm (a+b) 3,Nat.mul_add,pow_add]
    rw [pow_add,pow_add]
    ring

theorem stair {n : ℤ} (hn : n%2=1) {a b : ℕ} (ha : 0<a) (hb : 0<b) (hba : b≤a)
    (L : ℕ) :
    ∃ x y z : ℤ, ∀ j≤L,
      (3*b+2≤j → Precise n (sample x) (sample y) (sample z) j (2*b)) ∧
      (3*a+b+2≤j → Precise n (sample x) (sample y) (sample z) j (2*(a+b))) := by
  have hn' : (n:ZMod 2)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  obtain ⟨x,y,z,hx,hy,dy,dz,h⟩ := stair_data hn' ha hb L
  refine ⟨x,y,z,?_⟩
  intro j hj
  constructor
  · intro e
    have dy' := sample_scaled dy (j:=j) (by omega)
    have dz' := sample_scaled (k:=b) ((pow_dvd_pow _ (show b≤a+b by omega)).trans dz)
      (j:=j) (by omega)
    have h' := dvd_trans (pow_dvd_pow (2:ℤ) (show j+2*b≤L+2*(a+b) by omega)) h
    unfold Precise
    rw [sample_kept hx e,show x^3+(sample y).val j^3+(sample z).val j^3-n =
      x^3+y^3+z^3-n+((sample y).val j^3-y^3)+((sample z).val j^3-z^3) by ring]
    exact dvd_add (dvd_add h' dy') dz'
  · intro e
    have dz' := sample_scaled dz (j:=j) (by omega)
    have h' := dvd_trans (pow_dvd_pow (2:ℤ) (show j+2*(a+b)≤L+2*(a+b) by omega)) h
    unfold Precise
    rw [sample_kept hx (by omega),sample_kept hy e,show x^3+y^3+(sample z).val j^3-n =
      x^3+y^3+z^3-n+((sample z).val j^3-z^3) by ring]
    exact dvd_add h' dz'

#print axioms stair
end ThreeCubesResearch.XS.Sparse
