import Dec28XSRawBound
import Dec28XSFixed

/-! Matching upper constructions for the ordinary binary prefixes. -/
namespace ThreeCubesResearch.XS.Binary

theorem raw_kept {a : ℤ} {j k : ℕ} (p : 0≤a) (ha : a≤2^(k+1)) (hj : k+2≤j) :
    (raw a).val j=a := Int.emod_eq_of_lt p
  (ha.trans_lt (pow_lt_pow_right₀ (by decide) (by omega)))

theorem positive_lift {n : ℤ} {k : ℕ} (hn : (n:ZMod 2)≠0) (hk : 0<k) :
    ∃ x w : ℤ, n=x^3+2^k*w ∧ (w:ZMod 2)≠0 ∧ 0≤x ∧ x≤2^(k+1) := by
  obtain ⟨x,w,e,hw,hx⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=k)
    (by decide) (by decide) hn hk (by decide : (0:ℤ)<1) ((2:ℤ)^k)
  norm_num at e hx
  have := abs_le.mp hx
  exact ⟨x,w,e,hw,by omega,by rw [pow_succ]; omega⟩

theorem raw_scaled {a : ℤ} {j k : ℕ} (ha : (2:ℤ)^k∣a) (hj : k≤j) :
    (2:ℤ)^(j+2*k) ∣ (raw a).val j^3-a^3 := by
  have e : (2:ℤ)^j∣(raw a).val j-a :=
    (Int.mod_modEq a _).symm.dvd
  obtain ⟨u,hu⟩ : (2:ℤ)^k∣(raw a).val j :=
    by simpa using dvd_add (dvd_trans (pow_dvd_pow (2:ℤ) hj) e) ha
  obtain ⟨v,hv⟩ := ha
  obtain ⟨s,hs⟩ := e
  refine ⟨s*(u^2+u*v+v^2),?_⟩
  rw [pow_add,Nat.mul_comm 2 k,pow_mul,hu,hv]
  rw [hu,hv] at hs
  linear_combination (2^k:ℤ)^2*(u^2+u*v+v^2)*hs

theorem raw_data {n : ℤ} (hn : (n:ZMod 2)≠0) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (L : ℕ) :
    ∃ x y z : ℤ, 0≤x ∧ x≤2^(3*b+1) ∧ 0≤y ∧ y≤2^(3*a+b+1) ∧ (2:ℤ)^b∣y ∧ (2:ℤ)^(a+b)∣z ∧
      (2:ℤ)^(L+2*(a+b)) ∣ x^3+y^3+z^3-n := by
  obtain ⟨x,w,e1,hw,px,hx⟩ := positive_lift hn (k:=3*b) (by omega)
  obtain ⟨d,v,e2,hv,pd,hd⟩ := positive_lift hw (k:=3*a) (by omega)
  obtain ⟨u,t,e3,_,_⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=L+1)
    (by decide) (by decide) hv (by omega) (by decide : (0:ℤ)<1) 0
  norm_num at e3
  refine ⟨x,2^b*d,2^(a+b)*u,px,hx,mul_nonneg (by positivity) pd,?_,dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
  · rw [show 3*a+b+1=b+(3*a+1) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  · refine dvd_trans (pow_dvd_pow (2:ℤ) (show L+2*(a+b)≤3*b+(3*a+(L+1)) by omega)) ?_
    refine ⟨-t,?_⟩
    rw [e1,e2,e3,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm b 3,
      Nat.mul_comm (a+b) 3,Nat.mul_add,pow_add]
    rw [pow_add,pow_add]
    ring

theorem raw_stair {n : ℤ} (hn : n%2=1) {a b : ℕ} (ha : 0<a) (hb : 0<b) (hba : b≤a)
    (L : ℕ) :
    ∃ x y z : ℤ, Precise n (raw x) (raw y) (raw z) L 0 ∧ ∀ j≤L,
      (3*b+2≤j → Precise n (raw x) (raw y) (raw z) j (2*b)) ∧
      (3*a+b+2≤j → Precise n (raw x) (raw y) (raw z) j (2*(a+b))) := by
  have hn' : (n:ZMod 2)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  obtain ⟨x,y,z,px,hx,py,hy,dy,dz,h⟩ := raw_data hn' ha hb L
  refine ⟨x,y,z,?_,?_⟩
  · have e (a : ℤ) : a ≡ (raw a).val L [ZMOD (2:ℤ)^L] := (Int.mod_modEq _ _).symm
    have d : n ≡ x^3+y^3+z^3 [ZMOD (2:ℤ)^L] :=
      Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (by omega : L≤L+2*(a+b))).trans h)
    exact (d.trans ((((e x).pow 3).add ((e y).pow 3)).add ((e z).pow 3))).dvd
  intro j hj
  constructor
  · intro e
    have dy' := raw_scaled dy (j:=j) (by omega)
    have dz' := raw_scaled (k:=b) ((pow_dvd_pow _ (show b≤a+b by omega)).trans dz)
      (j:=j) (by omega)
    have h' := dvd_trans (pow_dvd_pow (2:ℤ) (show j+2*b≤L+2*(a+b) by omega)) h
    unfold Precise
    rw [raw_kept px hx e,show x^3+(raw y).val j^3+(raw z).val j^3-n =
      x^3+y^3+z^3-n+((raw y).val j^3-y^3)+((raw z).val j^3-z^3) by ring]
    exact dvd_add (dvd_add h' dy') dz'
  · intro e
    have dz' := raw_scaled dz (j:=j) (by omega)
    have h' := dvd_trans (pow_dvd_pow (2:ℤ) (show j+2*(a+b)≤L+2*(a+b) by omega)) h
    unfold Precise
    rw [raw_kept px hx (by omega),raw_kept py hy e,show x^3+y^3+(raw z).val j^3-n =
      x^3+y^3+z^3-n+((raw z).val j^3-z^3) by ring]
    exact dvd_add h' dz'


#print axioms raw_stair
end ThreeCubesResearch.XS.Binary
