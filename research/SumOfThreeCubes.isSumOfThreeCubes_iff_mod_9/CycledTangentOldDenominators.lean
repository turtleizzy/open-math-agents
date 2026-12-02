import TangentPencil

/-! A cyclic permutation of a tangent point, followed by a chord through its
source, clears every old prime for which the target and all numerator coordinates are units. -/
namespace ThreeCubesResearch.CycledTangentOldDenominators
open CubicPath TangentPencil

variable {R : Type*} [CommRing R]

def point (a b c d : R) : Point R := ![a,b,c,d]
def direction (n a b d t : R) : Point R := ![t*b^2+n*d^2,-t*a^2,0,a^2]
def cyclePoint (P : Point R) : Point R := ![P 1,P 2,P 0,P 3]
def companion (n a b c d t : R) : Point R :=
  cyclePoint (third n (point a b c d) (direction n a b d t))

theorem tangent_equation (n a b c d t : R) :
    mix n (point a b c d) (direction n a b d t)=0 := by
  simp [mix,point,direction]; ring

theorem points_on {n a b c d t : R} (h : On n (point a b c d)) :
    On n (companion n a b c d t) ∧ On n (chord n (point a b c d) (companion n a b c d t)) := by
  have hp := third_on h (tangent_equation n a b c d t)
  have hc (P : Point R) (hp : On n P) : On n (cyclePoint P) := by
    simpa [On,cyclePoint,add_comm,add_left_comm,add_assoc] using hp
  have hb := hc _ hp
  exact ⟨hb,chord_on h hb⟩

def k (a b c : R) := a^2*b+b^2*c+c^2*a
def ell (a b c : R) := b^2*c^2-a^4
def s (a b : R) := a*b*(a^3+b^3)
def g (n a b c t : R) := (t^3*(b^6-a^6)-n*a^6)*k a b c-3*t^3*s a b*ell a b c

theorem old_values (n a b c t : R) :
    (companion n a b c 0 t) 3 = -3*t^2*s a b*a^2 ∧
    mix n (point a b c 0) (companion n a b c 0 t) = g n a b c t ∧
    chord n (point a b c 0) (companion n a b c 0 t) 3 =
       -g n a b c t*(companion n a b c 0 t 3) := by
  have he : mix n (point a b c 0) (companion n a b c 0 t) = g n a b c t := by
    simp [companion,cyclePoint,third,mix,surface,point,direction,g,k,ell,s]; ring
  refine ⟨?_,he,?_⟩
  · simp [companion,cyclePoint,third,mix,surface,point,direction,s]; ring
  · unfold chord
    rw [he]
    simp [point]

section Field
variable {K : Type*} [Field K]

theorem polar_separation {a b c : K} (h3 : (3:K)≠0) (ha : a≠0) (hc : c≠0)
    (h : a^3+b^3+c^3=0) : k a b c≠0 ∨ ell a b c≠0 := by
  by_contra! hh
  obtain ⟨hk,hl⟩ := hh
  unfold k at hk
  unfold ell at hl
  have factor : (b*c-a^2)*(b*c+a^2)=0 := by linear_combination hl
  rcases mul_eq_zero.mp factor with hp|hm
  · have one : a*(c^2+2*a*b)=0 := by linear_combination hk-b*hp
    have h2 := (mul_eq_zero.mp one).resolve_left ha
    have h3c : c^3+2*a^3=0 := by linear_combination c*h2-2*a*hp
    have h3b : b^3-a^3=0 := by linear_combination h-h3c
    have h3bc : b^3*c^3=a^6 := by rw [←mul_pow,sub_eq_zero.mp hp]; ring
    exact mul_ne_zero h3 (pow_ne_zero 6 ha) (by linear_combination a^3*h3c+c^3*h3b-h3bc)
  · exact mul_ne_zero (pow_ne_zero 2 hc) ha (by linear_combination hk-b*hm)

theorem choose_sign {n a b c : K} (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (hn : n≠0) (ha : a≠0) (hb : b≠0) (hc : c≠0) (h : a^3+b^3+c^3=0) :
    ∃ t : K, (t=1 ∨ t= -1) ∧ companion n a b c 0 t 3≠0 ∧
      chord n (point a b c 0) (companion n a b c 0 t) 3≠0 := by
  have hs : s a b≠0 := by
    unfold s
    apply mul_ne_zero (mul_ne_zero ha hb)
    intro bad
    exact pow_ne_zero 3 hc (by linear_combination h-bad)
  have one_of_two : g n a b c 1 ≠ 0 ∨ g n a b c (-1) ≠ 0 := by
    by_contra! both
    obtain ⟨hpos,hneg⟩ := both
    unfold g at hpos hneg
    have zero : 2*n*a^6*k a b c=0 := by linear_combination -hpos-hneg
    have hk := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (mul_ne_zero h2 hn) (pow_ne_zero 6 ha))
    have hl := (polar_separation h3 ha hc h).resolve_left (not_ne_iff.mpr hk)
    rw [hk] at hpos
    exact mul_ne_zero (mul_ne_zero h3 hs) hl (by linear_combination -hpos)
  obtain ⟨t,hsign,ht,hg⟩ : ∃ t : K, (t=1 ∨ t= -1) ∧ t≠0 ∧ g n a b c t≠0 := by
    rcases one_of_two with pos|neg
    · exact ⟨1,Or.inl rfl,one_ne_zero,pos⟩
    · exact ⟨-1,Or.inr rfl,neg_ne_zero.mpr one_ne_zero,neg⟩
  obtain ⟨hden,_,hchord⟩ := old_values n a b c t
  have hden' : companion n a b c 0 t 3≠0 := by
    rw [hden]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 ht)) hs) (pow_ne_zero 2 ha)
  exact ⟨t,hsign,hden',hchord ▸ mul_ne_zero (neg_ne_zero.mpr hg) hden'⟩
end Field

#print axioms tangent_equation
#print axioms points_on
#print axioms old_values
#print axioms polar_separation
#print axioms choose_sign
end ThreeCubesResearch.CycledTangentOldDenominators
