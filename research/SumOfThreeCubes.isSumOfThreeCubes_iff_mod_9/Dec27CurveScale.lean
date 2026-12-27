import Dec26GUCovariant
import Mathlib

/-! Scale cancellation and an exact small-congruence test for rational pairs. -/
namespace ThreeCubesResearch.CurveScale

variable {x y d : ℚ} {n S z U R M A e B : ℤ}

theorem pair_integral {q : ℤ} (hs : x+y=S) (hq : x^2-x*y+y^2=q) :
    ∃ a b : ℤ, x=a ∧ y=b := by
  have hd : ((3:ℤ):ℚ)*(x-y)^2 = ((4*q-S^2:ℤ):ℚ) := by
    push_cast
    linear_combination 4*hq - (x+y+S)*hs
  obtain ⟨w,hw⟩ := GUCovariant.squarefree_root Int.prime_three.squarefree hd
  rw [hw] at hd
  have hw' : 3*w^2=4*q-S^2 := by exact_mod_cast hd
  obtain ⟨a,ha⟩ := Int.two_dvd_mul_add_one S
  obtain ⟨b,hb⟩ := Int.two_dvd_mul_add_one w
  have sa : 2 ∣ S^2+S := ⟨a,by linear_combination ha⟩
  have wb : 2 ∣ w^2+w := ⟨b,by linear_combination hb⟩
  obtain ⟨u,hu⟩ := (show 2 ∣ S+w by omega)
  have hu' : (S:ℚ)+w=2*u := by exact_mod_cast hu
  refine ⟨u,S-u,?_,?_⟩ <;> push_cast <;> linarith

/-- The reciprocal scale is forced once the pair sum and third coordinate are given. -/
theorem scale_eq (hn : n ≠ 0) (h : x^3+y^3+(z:ℚ)^3=n) (hs : x+y=S)
    (ht : d*S=3*n*U) (hz : d*z=n*(R:ℚ)) :
    d = 3*U*(x^2-x*y+y^2) + R*(z:ℚ)^2 := by
  apply mul_left_cancel₀ (show (n:ℚ) ≠ 0 by exact_mod_cast hn)
  linear_combination -d*h + d*(x^2-x*y+y^2)*hs + (x^2-x*y+y^2)*ht + (z:ℚ)^2*hz

theorem pair_test (hn : n ≠ 0) (h : x^3+y^3+(z:ℚ)^3=n) (hs : x+y=S)
    (ht : d*S=3*n*U) (hz : d*z=n*(R:ℚ))
    (hc : IsCoprime U (3*M)) (ha : 3*(M:ℚ)*x=A) :
    (∃ a b : ℤ, x=a ∧ y=b) ↔ ∃ e : ℤ, d=e ∧ 3 ∣ e-R*z^2 := by
  have he := scale_eq hn h hs ht hz
  constructor
  · rintro ⟨a,b,rfl,rfl⟩
    exact ⟨3*U*(a^2-a*b+b^2)+R*z^2,by exact_mod_cast he,
      U*(a^2-a*b+b^2),by ring⟩
  rintro ⟨e,rfl,w,hw⟩
  let Q := x^2-x*y+y^2
  have hw' : (e:ℚ)-R*(z:ℚ)^2=3*w := by exact_mod_cast hw
  have hQ : U*Q=(w:ℚ) := by dsimp [Q]; linarith only [he, hw']
  let C := 3*M*S-A
  have hy : 3*(M:ℚ)*y=C := by
    dsimp [C]
    push_cast
    linear_combination 3*(M:ℚ)*hs-ha
  have hP : (3*(M:ℚ))^2*Q=((A^2-A*C+C^2:ℤ):ℚ) := by
    dsimp [Q]
    push_cast
    rw [← ha, ← hy]
    ring
  obtain ⟨i,j,hij⟩ := hc.pow_right (n := 2)
  have hi : (i:ℚ)*U+j*(3*(M:ℚ))^2=1 := by exact_mod_cast hij
  apply pair_integral (q := i*w+j*(A^2-A*C+C^2)) hs
  change Q = _
  push_cast at hP ⊢
  linear_combination (i:ℚ)*hQ + (j:ℚ)*hP - Q*hi

theorem square_dvd {D : ℤ} (hn : n ≠ 0) (h : x^3+y^3+(z:ℚ)^3=n) (hs : x+y=S)
    (ht : d*S=3*n*U) (hz : d*z=n*(R:ℚ)) (hb : D=d*(B:ℚ)^2)
    (hp : ∃ a b : ℤ, x=a ∧ y=b) : B^2 ∣ D := by
  obtain ⟨a,b,rfl,rfl⟩ := hp
  have he := scale_eq hn h hs ht hz
  rw [he,mul_comm] at hb
  exact ⟨3*U*(a^2-a*b+b^2)+R*z^2,by exact_mod_cast hb⟩

variable {D P L : ℤ} {w : ℚ}

/-- An integral test involving just the scale, the two ratios and a congruence. -/
def Test (n U R B D : ℤ) : Prop :=
  ∃ e S z : ℤ, D=e*B^2 ∧ e*S=3*n*U ∧ e*z=n*R ∧ 3 ∣ e-R*z^2

def Whole (x y w : ℚ) : Prop :=
  ∃ a b c : ℤ, x=a ∧ y=b ∧ w=c

theorem test_iff (hn : n ≠ 0) (hb : B ≠ 0) (hd : d ≠ 0) (hD : D=d*(B:ℚ)^2)
    (hc : IsCoprime U (3*M)) (h : x^3+y^3+w^3=n)
    (hs : d*(x+y)=3*n*U) (hz : d*w=n*(R:ℚ))
    (hlin : 3*(M:ℚ)*x=P*w+L*(x+y)) :
    Whole x y w ↔ Test n U R B D := by
  have get {s t : ℤ} (hu : x+y=s) (hv : w=t) : 3*(M:ℚ)*x=((P*t+L*s:ℤ):ℚ) := by
    rw [hlin,hu,hv]
    simp
  constructor
  · rintro ⟨a,b,c,ha,hb',rfl⟩
    have hp : x+y=((a+b:ℤ):ℚ) := by rw [ha,hb']; simp
    rw [hp] at hs
    obtain ⟨e,rfl,he⟩ := (pair_test hn h hp hs hz hc (get hp (t:=c) rfl)).mp ⟨a,b,ha,hb'⟩
    exact ⟨e,a+b,c,by exact_mod_cast hD,by exact_mod_cast hs,by exact_mod_cast hz,he⟩
  rintro ⟨e,S,z,hb',hu,hv,he⟩
  have hde : d=e := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show (B:ℚ) ≠ 0 by exact_mod_cast hb))
    rw [←hD]
    exact_mod_cast hb'
  have hp : x+y=S := by
    apply mul_left_cancel₀ hd
    rw [hs,hde]
    exact_mod_cast hu.symm
  have hw : w=z := by
    apply mul_left_cancel₀ hd
    rw [hz,hde]
    exact_mod_cast hv.symm
  have ha := get hp hw
  rw [hp] at hs
  rw [hw] at hz h
  obtain ⟨a,b,ha',hb''⟩ := (pair_test hn h hp hs hz hc ha).mpr ⟨e,hde,he⟩
  exact ⟨a,b,z,ha',hb'',hw⟩

end ThreeCubesResearch.CurveScale
