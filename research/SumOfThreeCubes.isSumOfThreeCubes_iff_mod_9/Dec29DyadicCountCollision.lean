import Dec29DyadicCountSpacing

/-! Coincident displacements force second-order contact at the odd modulus. -/
namespace ThreeCubesResearch.DyadicCount

open Stride Block

variable {m n D s t : ℤ} {A X Y W : Vec}

theorem second_order (a : m^2∣cube X-n) (b : m^2∣cube Y-n)
    (d : ∀ i, m∣Y i-X i) : m^2∣3*polar (X-Y) X := by
  choose V h using d
  have e : Y=X+m • V := by
    ext i
    exact sub_eq_iff_eq_add'.mp (h i)
  rw [e] at b ⊢
  have f := dvd_sub a b
  rw [sub_sub_sub_cancel_right] at f
  have u : 3*polar (X-(X+m • V)) X =
      cube X-cube (X+m • V)+m^2*(3*polar X V+m*cube V) := by
    simp [cube,polar];ring
  rw [u]
  exact dvd_add f (dvd_mul_right _ _)

theorem collision (a : m^2∣cube X-n) (b : m^2∣cube Y-n)
    (d : ∀ i, m∣Y i-X i) (e : A-D • X=s • W) (f : A-D • Y=t • W) :
    m^2∣((t-s)*3)*polar (A-D • X) X := by
  have h : (t-s) • (A-D • X)=(s*D) • (X-Y) := by
    ext i
    have x := congrFun e i
    have y := congrFun f i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at *
    linear_combination t*x-s*y
  have k := congrArg (fun P => polar P X) h
  have v (a : ℤ) (U : Vec) : polar (a • U) X=a*polar U X := by
    simp [polar];ring
  rw [v,v] at k
  rw [show (t-s)*3*polar (A-D • X) X=s*D*(3*polar (X-Y) X) by linear_combination 3*k]
  exact dvd_mul_of_dvd_right (second_order a b d) _

#print axioms second_order
#print axioms collision

end ThreeCubesResearch.DyadicCount
