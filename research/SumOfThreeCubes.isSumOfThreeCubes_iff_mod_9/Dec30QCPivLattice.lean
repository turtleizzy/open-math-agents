import Dec30QCPivBase

/-! Two independent short evaluation vectors for the deformed level. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


theorem left (hn : ¬∃ i : ℤ, i^3=n) (he : form k r y z=n) :
    ∃ c A B, Proj.Factor n c r y z A B := by
  have h : y+z ≠ 0 := by
    intro v
    have a : y = -z := by omega
    exact hn ⟨r,by unfold form at he; rw [a] at he; linear_combination he⟩
  have d : y+z ∣ n-r^3 :=
    ⟨(beta y z).norm-3*k*(beta r z).norm,by
      rw [←he]; simp only [form,norm_formula,beta]; ring⟩
  obtain ⟨c,A,hc,_,a,b⟩ := ThreeFactors.short (fun i e => hn ⟨i,e.symm⟩) h d
  obtain ⟨B,e⟩ := divides_adjoint d a
  refine ⟨c,A,B,hc,b,a,sc_inj h ?_⟩
  rw [NormGrid.mul_comm,←mul_sc,←e,adj_cancel,b,sc_sc,_root_.mul_comm c]

theorem right_divisor (he : form k r y z=n) :
    (beta r z).norm ∣ n-y^3 := by
  refine ⟨r+z-3*k*(y+z),?_⟩
  rw [←he]
  simp only [form,norm_formula,beta]
  ring

theorem beta_ne (hr : r ≠ 0) (z : ℤ) : beta r z ≠ 0 := by
  intro e
  exact hr (congrArg re e)

theorem right (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0) (he : form k r y z=n) :
    ∃ q E, (q ≠ 0 ∧ q.norm ≤ twistBound n) ∧
      N (n:Eis) E=q*beta r z ∧ beta r z ∣ ev (y:Eis) E := by
  have hb := beta_ne hr z
  have h₀ : n ≠ 0 := fun e => hn ⟨0,by simp [e]⟩
  obtain ⟨s,hs,hn₁,hn₂⟩ := scale_exists |n| (by have := abs_pos.mpr h₀; omega)
  obtain ⟨u,v,w,h,hv,T,ht,hlt,hu,h₁,h₂⟩ := short_weighted s y hs _ hb
  let E : Vec Eis := ⟨u,v,w⟩
  have g : Small E s T := by
    refine ⟨max_le hu.1 hu.2,max_le h₁.1 h₁.2,?_⟩
    change s * max |w.re| |w.im| ≤ T
    rcases le_total |w.re| |w.im| with a|a
    · rw [max_eq_right a]; exact h₂.2
    · rw [max_eq_left a]; exact h₂.1
  obtain ⟨q,b⟩ := N_dvd (B:=E) (right_divisor he) hv
  rw [_root_.mul_comm] at b
  have q₀ : q ≠ 0 := fun u => nonvanishing (B:=E) hn h (by rw [b,u,zero_mul])
  exact ⟨q,E,⟨q₀,twist_bound hs hn₁ hn₂ hb ht hlt g b⟩,b,hv⟩

#print axioms left
#print axioms right_divisor
#print axioms right

end Piv

end ThreeCubesResearch.QC
