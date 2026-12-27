import Dec27ReciprocalTurns

/-! A primitive family from the third power of the inverse unit. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

def R (y : ℤ) := 9*y^5-72*y^4+204*y^3-240*y^2+102*y-8
def S (y : ℤ) := -9*y^5+63*y^4-150*y^3+138*y^2-39*y+1
def T (y : ℤ) := 3*(y-2)*(y-1)*(3*y^2-9*y+2)
def L (y : ℤ) := -2*(3*y^2-9*y-4)
def M (y : ℤ) := 3*y^2-18*y-1

variable {d n k z y : ℤ}

theorem back (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) :
    norm d (z*R y) (S y) (k*z*T y) = n := by
  let r := 3*y^3-15*y^2+20*y-5
  let s := -3*y^3+12*y^2-11*y+1
  let t := 3*y^2-9*y+5
  have h2 : norm d (z*r) s (k*z*t)=n := by
    rw [←unit_step hn hk hy r s t,←inverse hn hk hy]
    unfold r s t
    congr 1 <;> ring
  rw [←unit_step hn hk hy (R y) (S y) (T y),←h2]
  unfold R S T r s t
  congr 1 <;> ring

theorem back_uv (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) :
    U d (z*R y) 1 (k*z*T y) (S y)=z*L y ∧ V (z*R y) 1 (k*z*T y) (S y)=M y := by
  have e : d*(k*z*T y)^2=z*(3-y)*y*T y^2 := by
    rw [hy]
    linear_combination k*z^2*T (k*z^2)^2*(hk-k*hn)
  unfold U V
  rw [mul_one,e,show k*z*T y*(z*R y)=y*T y*R y by rw [hy];ring]
  unfold T S R L M
  constructor <;> ring

theorem back_divisors (hk : n*k=3*z) (hy : y=k*z^2) :
    n∣S y-1 ∧ n∣k*z*T y := by
  refine ⟨⟨k^2*z*(-3*y^4+21*y^3-50*y^2+46*y-13),?_⟩,
    ⟨k^2*(y-2)*(y-1)*(3*y^2-9*y+2),?_⟩⟩
  · unfold S
    rw [hy]
    linear_combination -k*z*(-3*(k*z^2)^4+21*(k*z^2)^3-50*(k*z^2)^2+46*(k*z^2)-13)*hk
  · unfold T
    linear_combination -k*(y-2)*(y-1)*(3*y^2-9*y+2)*hk

theorem back_primitive (hk : 40∣k) (hy : y=k*z^2) : IsCoprime (k*z*T y) (S y) := by
  have hc : IsCoprime (k*z) (S y) := by
    refine ⟨z*(9*y^4-63*y^3+150*y^2-138*y+39),1,?_⟩
    unfold S
    rw [hy]
    ring
  have h : (21*y^3-99*y^2+132*y-44)*S y+
      (21*y^4-120*y^3+210*y^2-112*y+7)*T y=40 := by
    unfold S T
    ring
  apply hc.mul_left
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_one_iff]
  intro a ht hs
  have h40 : a∣40 := h ▸ dvd_add (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right ht _)
  exact Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp hc) a
    (dvd_mul_of_dvd_left (h40.trans hk) z) hs

theorem back_output (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) (h40 : 40∣k) :
    let t := k*z*T y
    let s := S y
    let u := z*L y
    let v := M y
    u^3+d*v^3=n*H t s d ∧ t*u+s*v=H t s d ∧ IsCoprime t s ∧
      IsCoprime u v ∧ IsCoprime v n ∧ n∣t ∧ n∣s-1 := by
  intro t s u v
  obtain ⟨hu,hv⟩ := back_uv hn hk hy
  obtain ⟨hs,ht⟩ := back_divisors hk hy
  have hac := back_primitive h40 hy
  have eh := back hn hk hy
  have ev := (oriented_seed (g:=1) (c:=s) (a:=t) (m:=n)
    (by simpa only [one_mul] using hs) (by simpa only [one_mul] using ht) (z*R y)).2
  have e := cancel_quadratic d (z*R y) 1 t s
  have j := align d (z*R y) 1 t s
  have hpr := primitive (r:=z*R y) (g:=1) (n:=n) (d:=d) hac
    (by simpa only [one_mul] using eh) ev
  dsimp only [t,s,u,v] at *
  rw [hu,hv,one_mul,one_mul,eh] at e
  rw [hu,hv,one_mul] at j
  rw [hu,hv] at hpr
  rw [hv] at ev
  exact ⟨e,j,hac,hpr,ev,ht,hs⟩

#print axioms back_output
end ThreeCubesResearch.ReciprocalPlane.Turn
