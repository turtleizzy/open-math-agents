import Dec27IDJetRatio

/-! Polynomial version of the second step in Dec28CubeJet and Dec28CubePoly.
    The integer expressions there are used over ℚ[X] to expose their degrees. -/

open Polynomial

noncomputable section
namespace ThreeCubesResearch.IDJetSecond

abbrev R := ℚ[X]

def H (a : R) : R := 8*a^4-60*a^3+258*a^2-557*a+729
def P (a : R) : R := 2*a^2-7*a+14
def slope (a : R) : R := 32*a^3-180*a^2+516*a-557
def curve (a : R) : R := 48*a^2-180*a+258

theorem raise_order (a r b c : R)
    (e : H a = 729*r)
    (f : r^2 ∣ 729+slope a*b+(slope a*c+curve a*b^2)*r) :
    r^3 ∣ H (a+r*(b+r*c)) := by
  obtain ⟨k,hk⟩ := f
  refine ⟨k+curve a*c*(2*b+r*c)+(32*a-60+8*r*(b+r*c))*(b+r*c)^3,?_⟩
  unfold H slope curve at *
  linear_combination e + r*hk

theorem move (r a b c : R) (h : a=b+r^3*c) (hb : r^3 ∣ H b) : r^3 ∣ H a := by
  obtain ⟨d,hd⟩ := hb
  refine ⟨d+c*(8*(a+b)*(a^2+b^2)-60*(a^2+a*b+b^2)+258*(a+b)-557),?_⟩
  unfold H at *
  rw [h]
  linear_combination hd

theorem substitute (a r u v w b c : R)
    (e : H a = 729*r)
    (f : r^2 ∣ 729+slope a*b+(slope a*c+curve a*b^2)*r)
    (ea : a=14112^3*u)
    (eb : b=3*u*14112^2*v)
    (ec : c=3*u*14112*(v^2+14112*w)) :
    r^3 ∣ H (u*(14112+v*r+w*r^2)^3) := by
  apply move _ _ _ (u*((v+w*r)^3+3*14112*w*(2*v+r*w))) _
    (raise_order a r b c e f)
  rw [ea,eb,ec]
  ring

def A : R := 14112^3*X
def J : R := 1+3855122432*X*(8*A^3-60*A^2+258*A-557)
def E : R := -336*(A-1)*P A
def F : R := -9220*A^3+54732*A^2-159159*A+193405
def G : R := 14112 + E*J + F*J^2
def T : R := X*G^3
def D : R := (1-T)*J
def V : R := (G*P T)*C (1/9:ℚ)

set_option maxHeartbeats 1200000 in
theorem layer : J^3 ∣ H T := by
  unfold T G
  apply substitute A _ _ _ _ _ _ (by unfold H J A; ring) _ rfl rfl rfl
  refine ⟨729 + 243*1792336896*X*
    (704*A^5-3936*A^4+7896*A^3-45560*A^2+159186*A-145377),?_⟩
  unfold slope curve J E F P A
  ring

theorem product : D^3 ∣ 1-X*V^3 := by
  have h : 729-T*P T^3 = (1-T)^3*H T := by unfold P H; ring
  obtain ⟨U,hU⟩ := layer
  have c : 729*C (1/9:ℚ)^3 = (1:R) := by
    rw [← map_pow, ← show C (729:ℚ) = (729:R) by exact map_ofNat C 729,←map_mul]
    norm_num
  rw [hU] at h
  refine ⟨U*C (1/9:ℚ)^3,?_⟩
  unfold D V
  unfold T at *
  linear_combination C (1/9:ℚ)^3 * h - c

#print axioms product
end ThreeCubesResearch.IDJetSecond
