import Dec30QCSolidForm

/-! Changing the imaginary constant coefficient avoids the real determinant in at most twelve consecutive samples. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

namespace Form
variable {G : ℤ → Form} {g : Form}

theorem homogeneous (hr : EAlong 1 (fun t => (G t).r) g.r)
    (hv : EAlong 2 (fun t => (G t).v) g.v)
    (hw : EAlong 3 (fun t => (G t).w) g.w) :
    Along 11 (fun t => (G t).res) g.res := by
  have a : EAlong 1 (fun t => (G t).A) g.A := hr.scale 3
  have b : EAlong 2 (fun t => (G t).B) g.B := (hr.square.sub hv).scale 3
  have c : EAlong 3 (fun t => (G t).C) g.C := (hr.cube.sub ((hv.scale 3).mul hr)).add hw
  have f := (a.im.mul a.re).sub b.im
  have u : Along 4 (fun t => (G t).U) g.U :=
    (((a.im.pow 2).mul b.re).sub (f.mul b.im)).sub (a.im.mul c.im)
  have v : Along 5 (fun t => (G t).V) g.V :=
    ((a.im.pow 2).mul c.re).sub (f.mul c.im)
  exact ((a.im.mul (v.pow 2)).sub ((b.im.mul u).mul v)).add (c.im.mul (u.pow 2))

theorem slope (k : ℤ) : (Form.mk ((k:Eis)*W) 0 0).res= -243*k^11 := by
  have a : (Form.mk ((k:Eis)*W) 0 0).A=⟨0,3*k⟩ := by
    apply QuadraticAlgebra.ext <;> simp [A,W]
  have b : (Form.mk ((k:Eis)*W) 0 0).B=⟨-3*k^2,-3*k^2⟩ := by
    apply QuadraticAlgebra.ext <;> simp [B,W,sq]
  have c : (Form.mk ((k:Eis)*W) 0 0).C=⟨k^3,0⟩ := by
    apply QuadraticAlgebra.ext <;> simp [C,W,pow_succ]
  simp only [res,U,V,a,b,c]
  ring

theorem step (r v w : Eis) {k : ℤ} (hk : 0 < k) :
    ∃ i : ℕ, i ≤ 11 ∧ (Form.mk (r+(i:Eis)*((k:Eis)*W)) v w).res ≠ 0 := by
  have h := homogeneous
    (G:=fun t => Form.mk (r+(t:Eis)*((k:Eis)*W)) v w)
    (g:=Form.mk ((k:Eis)*W) 0 0)
    (EAlong.line _ _) ((EAlong.const v).padded (by decide))
    ((EAlong.const w).padded (by decide))
  rw [slope] at h
  obtain ⟨i,hi,hu⟩ := h.sample (mul_ne_zero (by decide) (pow_ne_zero _ hk.ne'))
  exact ⟨i,hi,by simpa using hu⟩

theorem translated (g : Form) (k : ℤ) :
    Along 6 (fun t => (g.val (k*t)).norm) (k^6) := by
  have r : EAlong 1 (fun t => g.r+((k*t:ℤ):Eis)) (k:Eis) := by
    simpa [mul_comm k,Int.cast_mul] using EAlong.line g.r (k:Eis)
  have v := (EAlong.const g.v).padded (show 0 < 2 by decide)
  have w := (EAlong.const g.w).padded (show 0 < 3 by decide)
  have h := ((r.cube.sub ((v.scale 3).mul r)).add w).norm
  simp only [mul_zero,zero_mul,sub_zero,add_zero,map_pow,norm_intCast,Int.cast_id] at h
  rw [←pow_mul] at h
  simp only [shifted]
  exact h

end Form

#print axioms Form.step
#print axioms Form.translated

end Flag.Solid

end ThreeCubesResearch.QC
