import Dec27IDCoincidence

/-! The same parameter determinant controls finite congruences and real proximity. -/
namespace ThreeCubesResearch.ID.Coincidence

def size (u v : ℤ) := |u|+|v|
def ht (p h u v : ℤ) := |p|+|h| * size u v
def area (p q h k u v r s : ℤ) :=
  |p*q|+|p*(k*r)|+|p*(k*s)|+|q*(h*u)|+|q*(h*v)|+|h*k*(u*s-v*r)|

variable {g p q h k u v r s c d : ℤ}

theorem det_bound (u v r s : ℤ) : |u*s-v*r| ≤ size u v*size r s := by
  unfold size
  calc
    _ ≤ |u*s|+|v*r| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      linarith [mul_nonneg (abs_nonneg u) (abs_nonneg r),mul_nonneg (abs_nonneg v) (abs_nonneg s)]

theorem wedge (p q h k u v r s : ℤ) :
    ht p h u v*ht q k r s*|u*s-v*r| ≤ size u v*size r s*area p q h k u v r s := by
  have hn : 0 ≤ |p*q|+|p*(k*r)|+|p*(k*s)|+|q*(h*u)|+|q*(h*v)| := by positivity
  have hh := mul_le_mul_of_nonneg_left (det_bound u v r s) hn
  unfold ht size area
  unfold size at hh
  simp only [abs_mul] at hh ⊢
  linarith only [hh]

theorem separation (hj : Joint g p q h k u v r s)
    (hp : Scale c p h u v) (hq : Scale d q k r s) (hcd : c*d ≠ 0)
    (hne : u*s-v*r ≠ 0) :
    |g| * (ht p h u v*ht q k r s) ≤ |c*d| * (size u v*size r s)*area p q h k u v r s := by
  have hd := determinant hj hp hq
  have hle : |g| ≤ |c*d| * |u*s-v*r| := by
    rw [←abs_mul]
    exact Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hcd hne))
      ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hd))
  have h₁ : 0 ≤ ht p h u v*ht q k r s := by unfold ht size; positivity
  calc
    _ ≤ |c*d| * |u*s-v*r| * (ht p h u v*ht q k r s) :=
      mul_le_mul_of_nonneg_right hle h₁
    _ = |c*d| * (ht p h u v*ht q k r s*|u*s-v*r|) := by ring
    _ ≤ |c*d| * (size u v*size r s*area p q h k u v r s) :=
      mul_le_mul_of_nonneg_left (wedge ..) (abs_nonneg _)
    _ = _ := by ring

def minor (U V : Fin 4 → ℤ) (i j : Fin 4) := U i*V j-U j*V i

def lineSize (U V : Fin 4 → ℤ) :=
  |minor U V 0 1|+|minor U V 0 2|+|minor U V 0 3|+
  |minor U V 2 1|+|minor U V 3 1|+|minor U V 2 3|

theorem raw_area {U V : Fin 4 → ℤ} {x y a b : ℤ}
    (hp : a*U 0+x*V 0=p ∧ a*U 1+x*V 1=0 ∧ a*U 2+x*V 2=h*u ∧ a*U 3+x*V 3=h*v)
    (hq : b*U 0+y*V 0=0 ∧ b*U 1+y*V 1=q ∧ b*U 2+y*V 2=k*r ∧ b*U 3+y*V 3=k*s) :
    area p q h k u v r s = |a*y-b*x| * lineSize U V := by
  have hm (i j : Fin 4) :
      (a*y-b*x)*minor U V i j =
      (a*U i+x*V i)*(b*U j+y*V j)-(a*U j+x*V j)*(b*U i+y*V i) := by unfold minor; ring
  obtain ⟨P₀,P₁,P₂,P₃⟩ := hp
  obtain ⟨Q₀,Q₁,Q₂,Q₃⟩ := hq
  unfold area lineSize
  simp only [mul_add,←abs_mul,hm,P₀,P₁,P₂,P₃,Q₀,Q₁,Q₂,Q₃,zero_mul,mul_zero,sub_zero]
  rw [mul_comm q (h*u),mul_comm q (h*v),show h*k*(u*s-v*r)=h*u*(k*s)-h*v*(k*r) by ring]

theorem line_bound {U V : Fin 4 → ℤ} {x y a b : ℤ}
    (hp : a*U 0+x*V 0=p ∧ a*U 1+x*V 1=0 ∧ a*U 2+x*V 2=h*u ∧ a*U 3+x*V 3=h*v)
    (hq : b*U 0+y*V 0=0 ∧ b*U 1+y*V 1=q ∧ b*U 2+y*V 2=k*r ∧ b*U 3+y*V 3=k*s)
    (hc : Scale c p h u v) (hd : Scale d q k r s) (hcd : c*d ≠ 0)
    (hxy : a*y-b*x ≠ 0) (hne : u*s-v*r ≠ 0) :
    ht p h u v*ht q k r s ≤ |c*d| * (size u v*size r s)*lineSize U V := by
  have hh := separation (two_planes hp hq) hc hd hcd hne
  rw [raw_area hp hq] at hh
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hxy)
  calc
    _ ≤ _ := hh
    _ = _ := by ring

#print axioms wedge
#print axioms separation
#print axioms line_bound

end ThreeCubesResearch.ID.Coincidence
