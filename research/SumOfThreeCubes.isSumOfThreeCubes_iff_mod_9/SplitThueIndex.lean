import SplitMidpointRuling

/-! The cubic order and the index form of the selected Thue equation. -/
namespace ThreeCubesResearch.SplitThueIndex

def form {K : Type*} [CommRing K] (a b c d u v : K) :=
  a*u^3+b*u^2*v+c*u*v^2+d*v^3

theorem generator_polynomial {K : Type*} [CommRing K] (a b c d t : K) :
    (-a*t)^3-b*(-a*t)^2+a*c*(-a*t)-a^2*d= -a^2*form a b c d t 1 := by
  dsimp [form];ring

theorem order_table {K : Type*} [Field K] (a b c d w : K)
    (ha : a≠0) (root : w^3-b*w^2+a*c*w-a^2*d=0) :
    let t := (-a*c+b*w-w^2)/a
    w^2= -a*c+b*w-a*t ∧ w*t= -a*d ∧ t^2= -b*d+d*w-c*t := by
  intro t
  dsimp [t]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    linear_combination -root
  · field_simp
    linear_combination (w-b)*root

theorem lattice_square {K : Type*} [CommRing K] (a b c d w t u v : K)
    (ww : w^2= -a*c+b*w-a*t) (wt : w*t= -a*d)
    (tt : t^2= -b*d+d*w-c*t) :
    (u*w+v*t)^2= -a*c*u^2-2*a*d*u*v-b*d*v^2+
      (b*u^2+d*v^2)*w+(-a*u^2-c*v^2)*t := by
  linear_combination u^2*ww+2*u*v*wt+v^2*tt

theorem index_determinant {K : Type*} [CommRing K] (a b c d u v : K) :
    u*(-a*u^2-c*v^2)-v*(b*u^2+d*v^2)= -form a b c d u v := by
  dsimp [form];ring

#print axioms generator_polynomial
#print axioms order_table
#print axioms lattice_square
#print axioms index_determinant
end ThreeCubesResearch.SplitThueIndex
