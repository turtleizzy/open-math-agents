import Dec26TriSplit

/-! From an integral cubic norm to an exact quadratic norm and a
three-adically prescribed linear equation. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

def ell (A : Eis) := A.re + A.im

theorem transfer {m s p : ℤ} {C T b : Eis}
    (hc : IsCoprime m C.norm) (h : (m:Eis) ∣ C*b-(s:Eis))
    (hs : m ∣ ell (T * star C)*s - p*C.norm) :
    m ∣ ell (T*b) - p := by
  obtain ⟨u,hu⟩ := h
  have he : (C.norm:Eis)*(T*b)-(s:Eis)*(T*star C)=(m:Eis)*(T*star C*u) := by
    rw [norm_eis]
    linear_combination T*star C*hu
  have h' : C.norm*ell (T*b)-s*ell (T*star C) = m*ell (T*star C*u) := by
    have e := congrArg ell he
    simp only [ell,re_sub,im_sub,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at e ⊢
    linear_combination e
  obtain ⟨v,hv⟩ := hs
  apply hc.dvd_of_dvd_mul_left
  exact ⟨ell (T*star C*u)+v,by linear_combination h'+hv⟩

def Output (n p m : ℤ) : Prop :=
  ∃ x y z : ℤ, z^3+p*form x y=n ∧ m ∣ x+y-p

theorem project {n p : ℤ} {C T : Eis} (hn : n≠0) (hc : IsCoprime C (star C))
    (he : IsCoprime (24*n) C.norm) (h3 : IsCoprime 3 C.norm)
    (hw : ∃ w : ℤ, C.norm ∣ n-w^3)
    (hp : C.norm=T.norm*p) (hb : Base n (ell (T*star C)) (p*C.norm))
    (k : ℕ) : Output n p (3^k) := by
  have cn : C ≠ 0 := by
    rintro rfl
    rw [show (0:Eis).norm=0 by decide] at h3
    exact Int.prime_three.not_isUnit (h3.isUnit_of_dvd (dvd_zero _))
  obtain ⟨A,s,hA,hN,hd⟩ := outside hn hb k
  obtain ⟨z,b,hz,hs⟩ := exact_norm hn (pow_ne_zero k (by decide : (3:ℤ)≠0))
    hc (he.mul_left h3.pow_left) hw cn A hA
  have h : ((3^k:ℤ):Eis) ∣ C*b-(s:Eis) := by
    simpa only [sub_add_sub_cancel] using dvd_add hs hN
  refine ⟨(T*b).re,(T*b).im,z,?_,transfer h3.pow_left h hd⟩
  change z^3+p*((T*b).re^2-(T*b).re*(T*b).im+(T*b).im^2)=n
  rw [←norm_formula,map_mul]
  rw [hp] at hz
  linear_combination hz

#print axioms project
end ThreeCubesResearch.TriLift
