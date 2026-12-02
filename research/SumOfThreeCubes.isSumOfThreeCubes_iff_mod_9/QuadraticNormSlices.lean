import UniformNormSlices

/-! The quadratic substitution from a single Eisenstein-norm seed, and its local congruences. -/

namespace ThreeCubesResearch.QuadraticNormSlices

variable {R : Type*} [CommRing R]

def seedNorm (m T : R) := T^3+m
def offset (m T : R) := T^4-8*m*T
def realPart (m T u : R) := 9*T^2*u^2-T^6-20*m*T^3+8*m^2
def imagPart (m T u : R) := -3*u^3+3*T*(T^3+4*m)*u

theorem norm_identity (m T u : R) :
    (realPart m T u)^2+3*(imagPart m T u)^2 =
    (offset m T+3*u^2)^3+64*(seedNorm m T)^3*m := by
  unfold realPart imagPart offset seedNorm
  ring

theorem inherits_three : ∀ m T u z : ZMod 3,
    seedNorm m T≠0 → 4*seedNorm m T*z=offset m T+3*u^2 → z=T := by decide

private def goodSeven (v : ZMod 7) := v≠0 ∧ v≠3 ∧ v≠4

theorem preserves_seven : ∀ m T : ZMod 7, goodSeven (seedNorm m T) →
    ∃ u z : ZMod 7, 4*seedNorm m T*z=offset m T+3*u^2 ∧ goodSeven (seedNorm m z) := by
  unfold goodSeven
  decide

theorem roots (m T : R) (theta : R) (e : theta^3=m) :
    (2*theta^2-2*T*theta-T^2)^2=offset m T+4*seedNorm m T*theta := by
  unfold offset seedNorm
  rw [←e]
  ring

#print axioms norm_identity
#print axioms inherits_three
#print axioms preserves_seven
#print axioms roots

end ThreeCubesResearch.QuadraticNormSlices
