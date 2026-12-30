import Dec30QCKitBranch

/-! The denominator norm controls a compatible division, even at primes dividing s. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

theorem co_move {m a d : ℤ} (h : IsCoprime m a) (e : a ≡ d [ZMOD m]) :
    IsCoprime m d := by
  obtain ⟨u,v,f⟩ := h
  obtain ⟨w,g⟩ := e.dvd
  exact ⟨u-v*w,v,by linear_combination f + v*g⟩

namespace Branch

variable {n c m t u : ℤ} (b : Branch n c)

theorem unit (h : IsCoprime m b.delta) (r : m ∣ t^3-c) :
    IsCoprime m (b.W t) := by
  let a := b.D*b.E
  let d := b.U*b.C
  have e : b.delta ≡ b.W t*(a^2+a*d*t+(d*t)^2) [ZMOD m] := by
    rw [Int.modEq_iff_dvd,show b.W t*(a^2+a*d*t+(d*t)^2)-b.delta =
      -d^3*(t^3-c) by unfold W delta a d;ring]
    exact dvd_mul_of_dvd_right r _
  exact (co_move h e).of_mul_right_left

def QuotAt (m t : ℤ) (x : Vec) := ∀ i, b.W t*x i ≡ b.X t i [ZMOD m]

theorem point (h : IsCoprime m b.delta) (r : m ∣ t^3-c) :
    ∃ x, b.QuotAt m t x := by
  obtain ⟨u,v,w⟩ := b.unit h r
  refine ⟨v • b.X t,fun i => ?_⟩
  rw [Int.modEq_iff_dvd,Pi.smul_apply,smul_eq_mul]
  exact ⟨u*b.X t i,by linear_combination -b.X t i*w⟩

variable {b} {x y : Vec}

theorem QuotAt.hit (e : b.QuotAt m t x) (h : IsCoprime m b.delta)
    (r : m ∣ t^3-c) : m ∣ cube x-n := by
  have f : b.W t^3 * cube x ≡ cube (b.X t) [ZMOD m] := by
    unfold cube
    rw [mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow]
    exact (((e 0).pow 3).add ((e 1).pow 3)).add ((e 2).pow 3)
  have g : n*b.W t^3 ≡ cube (b.X t) [ZMOD m] := by
    rw [Int.modEq_iff_dvd,b.cube_eq]
    exact dvd_mul_of_dvd_right r _
  apply (show IsCoprime m (b.W t^3) from (b.unit h r).pow_right).dvd_of_dvd_mul_left
  rw [mul_sub,mul_comm _ n]
  exact (g.trans f.symm).dvd

theorem QuotAt.restrict {l : ℤ} (e : b.QuotAt m t x) (d : l ∣ m) :
    b.QuotAt l t x := fun i => (e i).of_dvd d

theorem QuotAt.unique (e : b.QuotAt m t x) (f : b.QuotAt m u y)
    (h : IsCoprime m b.delta) (r : m ∣ t^3-c)
    (d : t ≡ u [ZMOD m]) (i : Fin 3) : x i ≡ y i [ZMOD m] := by
  have hw : b.W t ≡ b.W u [ZMOD m] :=
    Int.ModEq.refl _ |>.sub (d.mul_left _)
  have ha : b.alpha t ≡ b.alpha u [ZMOD m] :=
    Int.ModEq.refl _ |>.sub ((d.pow 2).mul_left _)
  have hb : b.beta t ≡ b.beta u [ZMOD m] :=
    Int.ModEq.refl _ |>.sub (d.mul_left _)
  have hx : b.X t i ≡ b.X u i [ZMOD m] := (ha.mul_right _).sub (hb.mul_right _)
  have z := ((e i).trans hx).trans ((f i).symm.trans (hw.symm.mul_right _))
  rw [Int.modEq_iff_dvd]
  exact (b.unit h r).dvd_of_dvd_mul_left (by rw [mul_sub];exact z.dvd)

#print axioms QuotAt.hit
#print axioms QuotAt.unique
end Branch

end Kit

end ThreeCubesResearch.QC
