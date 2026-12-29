import Dec29StrideReady

/-! Propagating local contact to every vector in the fixed rational span. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {n : ℤ} {p e J i j k r : ℕ} {a b c x : Vec}

theorem det_polar (z : det a b c=0) (l : Fin 3) (x : Vec) :
    cross a b l*polar c x =
       cross c b l*polar a x+cross a c l*polar b x := by
  have d := congrArg (fun v => polar v x) (decomposition z l)
  simp [polar] at d ⊢
  linear_combination d

theorem Rate.single (q : Rate s n p e J) (hp : p.Prime) (li : J≤ i)
    (act : s.step i≠0) (big : 100*(r+1) ≤ i/e) (ik : i≤ k)
    (eq : cross (s.step i) c=0) : (p:ℤ)^r ∣ polar c (s.T k) := by
  obtain ⟨l,ne⟩ := exists_coord act
  have d := dvd_mul_of_dvd_right (q.contact li ik) (c l)
  rw [show c l*(3*polar (s.step i) (s.T k)) =
      3*s.step i l*polar c (s.T k) by linear_combination -3*coord_move eq l (s.T k)] at d
  exact power_cancel hp d ((show Bits 2 3 by norm_num [Bits]).mul (q.width i li l))
    (mul_ne_zero (by decide) ne) (by omega)

theorem Rate.pair (q : Rate s n p e J) (hp : p.Prime) (li : J≤ i)
    (ij : i≤ j) (near : j≤8*i) (act : cross (s.step i) (s.step j)≠0)
    (big : 100*(r+1) ≤ i/e) (jk : j≤ k) (eq : det (s.step i) (s.step j) c=0) :
    (p:ℤ)^r ∣ polar c (s.T k) := by
  obtain ⟨l,ne⟩ := exists_coord act
  have x := q.contact li (ij.trans jk)
  have y : (p:ℤ)^(i/e) ∣ 3*polar (s.step j) (s.T k) :=
    (pow_dvd_pow _ (Nat.div_le_div_right ij)).trans (q.contact (li.trans ij) jk)
  have d := dvd_add (dvd_mul_of_dvd_right x (cross c (s.step j) l))
    (dvd_mul_of_dvd_right y (cross (s.step i) c l))
  rw [show cross c (s.step j) l*(3*polar (s.step i) (s.T k))+
        cross (s.step i) c l*(3*polar (s.step j) (s.T k)) =
        3*cross (s.step i) (s.step j) l*polar c (s.T k) by
          linear_combination -3*det_polar eq l (s.T k)] at d
  have t : j/e < 8*(i/e+1) := by
    rw [Nat.div_lt_iff_lt_mul q.pos,mul_assoc]
    have h : i<(i/e+1)*e := (Nat.div_lt_iff_lt_mul q.pos).mp (by omega)
    omega
  have z := (q.width i li).cross (q.width j (li.trans ij)) l
  exact power_cancel hp d ((show Bits 2 3 by norm_num [Bits]).mul z)
    (mul_ne_zero (by decide) ne) (by omega)

#print axioms Rate.single
#print axioms Rate.pair

end ThreeCubesResearch.Stride
