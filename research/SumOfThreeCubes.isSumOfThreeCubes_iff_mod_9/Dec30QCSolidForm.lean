import Dec30QCSolidDegree

/-! A real elimination determinant for a monic cubic over the Eisenstein integers. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

structure Form where
  r : Eis
  v : Eis
  w : Eis

def form (n : ℤ) (R : Vec Eis) : Form :=
  ⟨R.r,(n:Eis)*R.s*R.t,(n:Eis)*R.s^3+(n:Eis)^2*R.t^3⟩

def translate (R : Vec Eis) (x : ℤ) : Vec Eis :=
  ⟨R.r+(x:Eis),R.s,R.t⟩

namespace Form
variable (g : Form)

def A := 3*g.r
def B := 3*(g.r^2-g.v)
def C := g.r^3-3*g.v*g.r+g.w
def val (z : ℤ) := (z:Eis)^3+g.A*(z:Eis)^2+g.B*z+g.C
def deriv (z : ℤ) := 3*((g.r+(z:Eis))^2-g.v)
def disc := g.w^2-4*g.v^3
def U := g.A.im^2*g.B.re-(g.A.im*g.A.re-g.B.im)*g.B.im-g.A.im*g.C.im
def V := g.A.im^2*g.C.re-(g.A.im*g.A.re-g.B.im)*g.C.im
def res := g.A.im*g.V^2-g.B.im*g.U*g.V+g.C.im*g.U^2
def det := g.disc.norm*g.res

theorem shifted (z : ℤ) :
    g.val z=(g.r+(z:Eis))^3-3*g.v*(g.r+(z:Eis))+g.w := by
  unfold val A B C
  ring

theorem norm_value (n z : ℤ) (R : Vec Eis) :
    (form n R).val z=N (n:Eis) (translate R z) := by
  rw [shifted]
  simp only [form,N,translate]
  ring

theorem coords (z : ℤ) :
    (g.val z).re=z^3+g.A.re*z^2+g.B.re*z+g.C.re ∧
    (g.val z).im=g.A.im*z^2+g.B.im*z+g.C.im := by
  simp [val,←Int.cast_pow,re_mul,im_mul]

theorem elim (z : ℤ) :
    g.A.im^2*(g.val z).re-(g.A.im*z+g.A.im*g.A.re-g.B.im)*(g.val z).im =
      g.U*z+g.V := by
  rw [(g.coords z).1,(g.coords z).2]
  unfold U V
  ring

theorem divides {p z : ℤ} (h : (p:Eis) ∣ g.val z) : p ∣ g.res := by
  have k := components.mp h
  have t : p ∣ g.U*z+g.V := by
    rw [←g.elim z]
    exact dvd_sub (dvd_mul_of_dvd_right k.1 _) (dvd_mul_of_dvd_right k.2 _)
  rw [show g.res=g.U^2*(g.val z).im+
    (g.A.im*(g.V-g.U*z)-g.B.im*g.U)*(g.U*z+g.V) by
    rw [(g.coords z).2]; unfold res; ring]
  exact dvd_add (dvd_mul_of_dvd_right k.2 _) (dvd_mul_of_dvd_right t _)

end Form

#print axioms Form.norm_value
#print axioms Form.divides

end Flag.Solid

end ThreeCubesResearch.QC
