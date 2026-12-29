import Dec29SevenTransfer

/-! Small representatives at double precision from a lower bound in the gradient line. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh

variable {q : ℕ} {n L R : ℤ} {J X : Vec}

def separated (q : ℕ) (J : Vec) (L : ℤ) :=
  ∀ v, v≠0 → (∃ t : ℤ, ∀ i, (q:ℤ)∣v i-t*J i) → L≤ sz v

theorem sep_areas (unit : ∃ (W : Vec) (k : ℤ), dot W J+(q:ℤ)*k=1)
    (s : separated q J L) : areas q J L := by
  obtain ⟨W,k,h⟩ := unit
  rintro u v ⟨a,e⟩ ⟨b,f⟩ ne
  apply s _ ne
  refine ⟨dot W (cross u v),?_⟩
  intro i
  refine ⟨k*cross u v i+cross W v i*a-cross W u i*b,?_⟩
  unfold dot at h e f
  fin_cases i <;> simp [dot,cross]
  · linear_combination -(u 1*v 2-u 2*v 1)*h+(W 1*v 2-W 2*v 1)*e-(W 1*u 2-W 2*u 1)*f
  · linear_combination -(u 2*v 0-u 0*v 2)*h+(W 2*v 0-W 0*v 2)*e-(W 2*u 0-W 0*u 2)*f
  · linear_combination -(u 0*v 1-u 1*v 0)*h+(W 0*v 1-W 1*v 0)*e-(W 0*u 1-W 1*u 0)*f

theorem small (p : 0< q) (fr : frame (ker q J) R) (X : Vec) :
    ∃ w, ker q J w ∧ sz (X+(q:ℤ) • w)≤3*(q:ℤ)*R := by
  obtain ⟨u,v,w,hu,hv,hw,su,sv,sw,ne⟩ := fr
  have nz : det ((q:ℤ) • u) ((q:ℤ) • v) ((q:ℤ) • w) ≠ 0 := by
    rw [det_scale]
    exact mul_ne_zero (by positivity) ne
  have sm {u : Vec} (s : sz u ≤ R) : sz ((q:ℤ) • u) ≤ q*R := by
    rw [sc_sz,abs_of_nonneg (by positivity : (0:ℤ) ≤ q)]
    exact mul_le_mul_of_nonneg_left s (by positivity)
  obtain ⟨i,j,k,t⟩ := reduce _ _ _ nz (sm su) (sm sv) (sm sw) X
  refine ⟨-(i • u+j • v+k • w),?_,?_⟩
  · unfold ker
    rw [show dot (-(i • u+j • v+k • w)) J= -(i*dot u J+j*dot v J+k*dot w J) by simp [dot]; ring]
    exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _))
      (dvd_mul_of_dvd_right hw _))
  · rw [mul_assoc,smul_neg,←sub_eq_add_neg,smul_add,smul_add,smul_comm (q:ℤ) i,
      smul_comm (q:ℤ) j,smul_comm (q:ℤ) k]
    exact t

theorem height (p : 0< q) (l : 0< L) (s : L^3≤(q:ℤ)^2) (r : 0< R)
    (w : 128*(q:ℤ)≤ R*L)
    (unit : ∃ (W : Vec) (k : ℤ), dot W J+(q:ℤ)*k=1)
    (sep : separated q J L) (base : (q:ℤ)^2∣cube X-n)
    (mul : ∃ t : ℤ, ∀ i, (q:ℤ)∣X i^2-t*J i) :
    ∃ T, congr q T X ∧ (q:ℤ)^2∣cube T-n ∧ sz T≤6*(q:ℤ)*R := by
  obtain ⟨v,h,b⟩ := small p (transfer p l s r w (sep_areas unit sep)) X
  refine ⟨X+(q:ℤ) • v,?_,?_,by linarith⟩
  · intro i
    simp
  · apply (hit_move p base _).mpr
    apply dvd_mul_of_dvd_right
    obtain ⟨t,m⟩ := mul
    have d := dot_dvd v (X:=fun i => X i^2-t*J i) m
    rw [show dot v (fun i => X i^2-t*J i)=polar v X-t*dot v J by simp [dot,polar];ring] at d
    exact (dvd_sub_left (dvd_mul_of_dvd_right h t)).mp d

#print axioms sep_areas
#print axioms height

end ThreeCubesResearch.Seven
