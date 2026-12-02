import RamifiedPrimeDirectionSquare

/-! Local Kummer identities for the target-nine reciprocity restriction,
and the binary cubics for prime directions of variable twist. -/
namespace ThreeCubesResearch.NineDirectionReciprocity

theorem eisenstein {R : Type*} [CommRing R] (j : R) (root : j^2+j+1=0) :
    (1-j)^2= -3*j ∧ (1-j)^2*j^2= -3 := by
  constructor
  · linear_combination root
  · linear_combination (j^2-3*j+3)*root

theorem ratio {R : Type*} [CommRing R] (j x s : R) (root : j^2+j+1=0) :
    x+j*(3*s)=(x+3*s)+(1-j)^3*j^2*s := by
  linear_combination -(1-j)*s*((j^2-3*j+3)*root)

theorem kummer {R : Type*} [CommRing R] (j u c : R) (root : j^2+j+1=0) :
    (1+(1-j)*u)^3-(1+(1-j)^3*c)=
      (1-j)^3*(u^3-j^2*(1-j)*u^2-j^2*u-c) := by
  have h := (eisenstein j root).2
  linear_combination ((1-j)*u+(1-j)^2*u^2)*h

theorem unramified_residue : ∀ c : ZMod 3, c≠0 → ∀ t : ZMod 3, t^3-t-c≠0 := by decide +kernel

def form {R : Type*} [CommRing R] (k u l : R) := RamifiedPrimeDirectionSquare.leading u l (k*u)

theorem form_identity {R : Type*} [CommRing R] (k u l : R) :
    9*form k u l=(3*l-u)^3+(1+(3*k)^3)*u^3 ∧
    u^3+(-u+3*l)^3+(3*k*u)^3=9*form k u l := by
  constructor <;> dsimp [form,RamifiedPrimeDirectionSquare.leading] <;> ring

theorem examples : (1:ℤ)^3+2^3+6^3=9*5^2 ∧
    (-5:ℤ)^3+17^3+(-3)^3=9*23^2 ∧ (-1:ℤ)^3+4^3+6^3=9*31 := by norm_num

#print axioms eisenstein
#print axioms ratio
#print axioms kummer
#print axioms unramified_residue
#print axioms form_identity
#print axioms examples
end ThreeCubesResearch.NineDirectionReciprocity
