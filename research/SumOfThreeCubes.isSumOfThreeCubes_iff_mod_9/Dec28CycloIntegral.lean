import Dec28CycloLevel

/-! A restriction directly on three-cube representations, with no auxiliary congruence assumptions. -/
namespace ThreeCubesResearch.CycloGap

variable {P D A B C n l u v Q : ℤ} {j : ℕ}

theorem Near.raise (h : Near j u) (hq : Q≠0) :
    Near (Q.natAbs*j) (Q*u) := by
  obtain ⟨p,k,e,hp,hk,r,a⟩ := h
  exact ⟨p,Q*k,e,hp,mul_ne_zero hq hk,by rw [Int.natAbs_mul];gcongr,by rw [a,mul_assoc]⟩

theorem Near.mono (h : Near j u) {e : ℕ} (he : j≤e) : Near e u := by
  obtain ⟨p,k,f,hp,hk,r,a⟩ := h
  exact ⟨p,k,f,hp,hk,r.trans he,a⟩

theorem integral (hn : n≠0) (hp : B+C≠0) (hd : D≠0) (hg : B-C≠0) (hl : l≠0)
    (s : A^3+B^3+C^3=n*D^3) (b : ℤ) (e : ℕ) :
    ∃ H : ℤ, ∀ p r W x y z : ℤ, x^3+y^3+z^3=n → y+z=p →
      r*W=(B+C)^2+(B+C)*D*p+D^2*p^2 →
      (B+C)*x=A*p+l*((B+C)-D*p)*W → r^2≤b*|p| →
      Near e ((B+C)-D*p) → Near e W → r≤H := by
  let P := B+C
  let Q := n*P^3
  have hq : Q≠0 := mul_ne_zero hn (pow_ne_zero 3 hp)
  have seed : Seed P D A (B-C) n l := ⟨hp,hd,hg,hl,source s⟩
  obtain ⟨H,hh⟩ := power_bound (seed.dilate hq) (Q^5*l^3*P^9) (Q^4*b) (Q.natAbs*e)
  refine ⟨max 0 H,?_⟩
  intro p r W x y z f g k d m a w
  by_cases hr : r≤0
  · exact hr.trans (le_max_left _ _)
  have eq : P*x=A*p+l*E P D p W := by
    unfold E L P; rw [d];ring
  have pt := to_point (P:=P) (D:=D) k eq f g
  have ms : (Q^2*r)^2≤Q^4*b*|p| := by
    rw [show (Q^2*r)^2=Q^4*r^2 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left m (by positivity)
  have u : Near (Q.natAbs*e) (L (Q*P) (Q*D) p) := by
    rw [show L (Q*P) (Q*D) p=Q*((B+C)-D*p) by unfold L P;ring]
    exact a.raise hq
  have v : Near (Q.natAbs*e) W :=
    w.mono (le_mul_of_one_le_left (Nat.zero_le _) (Int.natAbs_pos.mpr hq))
  have j := hh p (Q^2*r) W x (y-z) pt ms u v
  exact ((le_mul_of_one_le_left (by omega : 0≤r) (one_sq hq)).trans j).trans (le_max_right _ _)

#print axioms integral

end ThreeCubesResearch.CycloGap
