import Dec30VTStride
import Dec30NXHBridge

/-! A single usable Pell unit supplies a progression of primitive quartic rows. -/
namespace ThreeCubesResearch.VT

open NX.Toric

set_option maxHeartbeats 1600000

namespace Chart

variable {n : ℤ} (p : Chart n)

abbrev Unit := Pell.Solution₁ p.disc
def U (e : p.Unit) := p.shift e.x e.y

def Qualifies (e : p.Unit) :=
  p.Ready (p.U e) e.y ∧ Full (3*n) (p.A (p.U e) e.y) (p.B (p.U e) e.y)
    (p.C (p.U e) e.y) (p.D (p.U e) e.y)

structure Path (p : Chart n) where
  e : p.Unit
  pos : 0 < e.x
  inc : 0 < e.y
  first : ℕ
  step : ℕ
  starts : 0 < first
  stride : 0 < step
  apply : ∀ j : ℕ, p.Qualifies (e^(first+step*j))

def Usable := ∃ e : p.Unit, 0 < e.x ∧ 0 < e.y ∧ IsCoprime (3*n) e.y

variable {p}

theorem usable {x y : ℤ} (h : x^2-p.disc*y^2=1) (v : IsCoprime (3*n) y) (d : 0 < p.disc) :
    p.Usable := by
  have z : y≠0 := by
    obtain ⟨a,b,q⟩ := v
    intro e
    rw [e] at q
    have u : (3:ℤ)∣1 := ⟨a*n,by linear_combination -q⟩
    omega
  have i : x≠0 := by
    intro e
    rw [e] at h
    nlinarith [mul_nonneg d.le (sq_nonneg y)]
  exact ⟨Pell.Solution₁.mk |x| |y| (by rwa [sq_abs,sq_abs]),abs_pos.mpr i,abs_pos.mpr z,
    by rw [Pell.Solution₁.y_mk,Int.isCoprime_iff_nat_coprime,
         Int.natAbs_abs];exact Int.isCoprime_iff_nat_coprime.mp v⟩

theorem progression {m T : ℤ} {e : p.Unit} (pos : 0 < e.x) (inc : 0 < e.y)
    (div : m∣p.disc) (nz : m≠0) (y : IsCoprime m e.y) (t : IsCoprime m T)
    (f : ∀ j : ℕ, m∣(e^(2*j+1)).x-e.x → m∣(e^(2*j+1)).y-T →
      p.Qualifies (e^(2*j+1))) : Nonempty p.Path := by
  obtain ⟨j,h⟩ := select_odd e div nz y t
  refine ⟨⟨e,pos,inc,2*j+1,2*m.natAbs,by omega,by
    have := Int.natAbs_pos.mpr nz;omega,?_⟩⟩
  intro i
  rw [show 2*j+1+2*m.natAbs*i=2*(j+m.natAbs*i)+1 by ring]
  exact f _ (h i).1 (h i).2

variable {m : ℤ} {e : p.Unit}

theorem lift_full (g : 3∣n)
    (a : Full n (p.A (p.U e) e.y) (p.B (p.U e) e.y) (p.C (p.U e) e.y)
      (p.D (p.U e) e.y)) :
    Full (3*n) (p.A (p.U e) e.y) (p.B (p.U e) e.y) (p.C (p.U e) e.y)
      (p.D (p.U e) e.y) :=
  ⟨⟨a.1.1,a.1.2.tripled g⟩,⟨a.2.1.1,a.2.1.2.tripled g⟩,a.2.2.1,a.2.2.2.tripled g⟩

#print axioms usable
#print axioms progression

end Chart

namespace Ramified

variable {w : ℤ} (r : Ramified w)

theorem path (s : r.chart.Usable) : Nonempty r.chart.Path := by
  obtain ⟨e,x,y,c⟩ := s
  have y0 : IsCoprime 3 e.y := c.of_mul_left_left
  have hw : IsCoprime w 9 := by
    rw [show (9:ℤ)=3^2 by decide];exact (tri r.unit).symm.pow_right
  have xe := (at_three (r:=r) e.prop y0).1
  refine Chart.progression x y r.multiple r.wn
    c.of_mul_left_right.of_mul_left_right hw ?_
  intro j _ h
  let u := e^(2*j+1)
  obtain ⟨ready,ok⟩ := local_row (r:=r) u.prop (three_keep e xe y0 j) h
  exact ⟨ready,Chart.lift_full (p:=r.chart) (e:=u) (dvd_mul_right 3 w) ok⟩

#print axioms path

end Ramified

end ThreeCubesResearch.VT
