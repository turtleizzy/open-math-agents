import Dec30FormSplit
import Dec29ICNHessian

/-! The product with prescribed volume gives an integral diagonalization. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 1600000

theorem real_matrix {t f d e b c h : ℝ} (nt : t≠0) (hd : discr e b c h = t^2) :
    ∃ L : M ℝ, |L.det| =1 ∧ ∀ x y z : ℝ,
      t^2*prod3 (L *ᵥ ![x,y,z])=prodForm e b c h (t*x+f*y+d*z) y z := by
  obtain ⟨u,v,w,i,j,k,hs,he⟩ := split (hd.symm ▸ sq_pos_of_ne_zero nt : 0< discr e b c h)
  let a := (t^2)⁻¹
  let L : M ℝ := !![a*t,a*(f+u),a*(d+i); t,f+v,d+j;t,f+w,d+k]
  refine ⟨L,?_,?_⟩
  · have hl : L.det=a*t*((v-u)*(k-i)-(w-u)*(j-i)) := by
      simp [L,det_fin_three]
      ring
    have h1 : L.det^2=1 := by
      rw [hl,mul_pow,hs,hd]
      unfold a
      field_simp
    nlinarith [abs_nonneg L.det,sq_abs L.det]
  intro x y z
  rw [← he]
  simp [prod3,L,Matrix.mulVec,a]
  field_simp
  ring

theorem integer_matrix {T : I → M ℤ} {t f d e b c h : ℤ}
    (nt : t≠0) (hd : discr e b c h = t^2)
    (hp : ∀ V : V ℤ, t^2*(combine T V).det =
      prodForm e b c h (t*V 0+f*V 1+d*V 2) (V 1) (V 2)) :
    ∃ L : M ℝ, |L.det| =1 ∧ ∀ v : V ℤ,
      prod3 (L *ᵥ lift v)=((combine T v).det:ℝ) := by
  have nt' : (t:ℝ)≠0 := by exact_mod_cast nt
  have hd' : discr (e:ℝ) b c h = (t:ℝ)^2 := by
    unfold discr at hd ⊢
    exact_mod_cast hd
  obtain ⟨L,hl,hp'⟩ := real_matrix (f:=f) (d:=d) nt' hd'
  refine ⟨L,hl,?_⟩
  intro v
  apply mul_left_cancel₀ (pow_ne_zero 2 nt')
  have he : lift v = ![(v 0:ℝ),(v 1:ℝ),(v 2:ℝ)] := by
    ext i
    fin_cases i <;> rfl
  rw [he,hp']
  have hi := (hp v).symm
  unfold prodForm at hi ⊢
  exact_mod_cast hi

#print axioms integer_matrix

end ThreeCubesResearch.Form
