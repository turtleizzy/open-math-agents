import Dec30QCSolidSample

/-! Leading homogeneous coefficients for Eisenstein-valued functions on an integer line. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

structure EAlong (d : ℕ) (f : ℤ → Eis) (a : Eis) : Prop where
  re : Along d (fun t => (f t).re) a.re
  im : Along d (fun t => (f t).im) a.im

namespace EAlong
variable {d e : ℕ} {f g : ℤ → Eis} {a b : Eis}

theorem const (a : Eis) : EAlong 0 (fun _ => a) a :=
  ⟨Along.const _,Along.const _⟩

theorem line (a b : Eis) : EAlong 1 (fun t => a+(t:Eis)*b) b := by
  constructor
  · simpa [re_mul] using Along.line a.re b.re
  · simpa [im_mul] using Along.line a.im b.im

theorem add (h : EAlong d f a) (k : EAlong d g b) :
    EAlong d (fun t => f t+g t) (a+b) :=
  ⟨h.re.add k.re,h.im.add k.im⟩

theorem sub (h : EAlong d f a) (k : EAlong d g b) :
    EAlong d (fun t => f t-g t) (a-b) :=
  ⟨h.re.sub k.re,h.im.sub k.im⟩

theorem mul (h : EAlong d f a) (k : EAlong e g b) :
    EAlong (d+e) (fun t => f t*g t) (a*b) := by
  constructor
  · exact (h.re.mul k.re).add ((h.im.scale (-1)).mul k.im)
  · exact ((h.re.mul k.im).add (h.im.mul k.re)).add ((h.im.scale (-1)).mul k.im)

theorem scale (h : EAlong d f a) (b : Eis) :
    EAlong d (fun t => b*f t) (b*a) := by simpa using (const b).mul h

theorem square (h : EAlong d f a) :
    EAlong (d+d) (fun t => f t^2) (a^2) := by simpa only [sq] using h.mul h

theorem cube (h : EAlong d f a) :
    EAlong (d+d+d) (fun t => f t^3) (a^3) := by simpa only [pow_succ _ 2] using h.square.mul h

theorem norm (h : EAlong d f a) : Along (d+d) (fun t => (f t).norm) a.norm := by
  simp only [norm_formula,sq]
  exact ((h.re.mul h.re).sub (h.re.mul h.im)).add (h.im.mul h.im)

theorem padded (h : EAlong d f a) (hl : d < e) : EAlong e f 0 :=
  ⟨h.re.padded hl,h.im.padded hl⟩

end EAlong

#print axioms EAlong.line
#print axioms EAlong.cube
#print axioms EAlong.norm

end Flag.Solid

end ThreeCubesResearch.QC
