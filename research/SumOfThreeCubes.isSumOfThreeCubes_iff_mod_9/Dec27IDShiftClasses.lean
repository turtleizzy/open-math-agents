import Dec27IDShiftMarker

/-! A single sequence of cubic-unit rotations avoids arbitrarily many squareclasses. -/
namespace ThreeCubesResearch.IDShift
open Filter NormGrid Topology
noncomputable section
variable {n x y z : ℤ} {θ : ℝ} {A U : Vec ℤ}

theorem rotDisc_stride (hn : ReciprocalPlane.Noncube n) (hx : θ^3=n) (hu : N n U=1)
    (he : 1<E θ U) (hx0 : x≠0) (hs : 0<(y+z)*(n*N n A)) {j : ℕ} (hj : 0<j) :
    ∀ᶠ k in atTop, ¬IsSquare (rotDisc n x y z A U k * rotDisc n x y z A U (k+j*2)) := by
  have hC := signE hx hs
  have ha : E θ A≠0 := by intro h;rw [h,mul_zero,zero_div] at hC;exact lt_irrefl _ hC
  have hs0 : y+z≠0 := by intro h;rw [h,zero_mul] at hs;omega
  have l := rotDisc_limit hx hu he ha x y z
  have hj' : 1<E θ (power n U j) := by rw [E_power hx];exact one_lt_pow₀ he hj.ne'
  have gap := unit_gap hn hx (power_unit hu j) hj' (neg_ne_zero.mpr (mul_ne_zero hs0 hx0))
  rw [E_power hx] at gap
  exact square_gap_stride hC he gap l

theorem common_square {c a b : ℤ} (hc : c≠0) (ha : IsSquare (c*a)) (hb : IsSquare (c*b)) :
    IsSquare (a*b) := by
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp ha
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hb
  have h : c^2*(a*b)=(u*v)^2 := by rw [mul_pow,←hu,←hv];ring
  obtain ⟨w,hw⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp (show c^2∣(u*v)^2 from ⟨a*b,h.symm⟩)
  rw [hw,mul_pow] at h
  exact (isSquare_iff_exists_sq _).mpr ⟨_,mul_left_cancel₀ (pow_ne_zero 2 hc) h⟩

theorem block_escape (D L : ℕ → ℤ) (H : ℤ)
    (hd : ∀ᶠ k in atTop, H<D k)
    (hs : ∀ j : ℕ, 0<j → ∀ᶠ k in atTop, ¬IsSquare (D k * D (k+j*2)))
    (hl : ∀ k, ∃ i : ℕ, i<4 ∧ L (k+2*i)≠0)
    (S : Finset ℤ) (hS : ∀ c ∈ S, c≠0) :
    ∀ᶠ k : ℕ in atTop, ∃ i : ℕ, i<4*(S.card+1) ∧ H<D (k+2*i) ∧ L (k+2*i)≠0 ∧
        ∀ c ∈ S, ¬IsSquare (c*D (k+2*i)) := by
  have all : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Set.Ico 1 (4*(S.card+1)),
      ¬IsSquare (D k * D (k+j*2)) :=
    (eventually_all_finite (Set.finite_Ico ..)).mpr (fun j hj => hs j hj.1)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hd.and all)
  filter_upwards [eventually_ge_atTop K] with k hk
  choose i hi hi' using fun p : Fin (S.card+1) => hl (k+2*(4*p.val))
  let f := fun p : Fin (S.card+1) => 4*p.val+i p
  have hf (p : Fin (S.card+1)) : f p<4*(S.card+1) := by
    have h := hi p
    unfold f
    omega
  by_contra! h
  have bad (p : Fin (S.card+1)) : ∃ c : S, IsSquare (c.val*D (k+2*f p)) := by
    have hl' : L (k+2*f p)≠0 := by simpa [f,mul_add,add_assoc] using hi' p
    obtain ⟨c,hc,he⟩ := h (f p) (hf p) (hK _ (by omega : K≤k+2*f p)).1 hl'
    exact ⟨⟨c,hc⟩,he⟩
  choose c hc using bad
  obtain ⟨p,q,hpq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have clash {p q : Fin (S.card+1)} (hpq : p<q) (he : c p=c q) : False := by
    have hlt : f p<f q := by
      have := hi p
      unfold f
      change p.val<q.val at hpq
      omega
    have hiq := hf q
    have t := (hK _ (by omega : K≤k+2*f p)).2 (f q-f p) ⟨by omega,by omega⟩
    rw [show k+2*f p+(f q-f p)*2=k+2*f q by omega] at t
    exact t (common_square (hS _ (c p).property) (hc p) (by rw [he];exact hc q))
  rcases lt_or_gt_of_ne hpq with e|e
  · exact clash e he
  · exact clash e he.symm

theorem rotDisc_escape (hn : ReciprocalPlane.Noncube n) (hx : θ^3=n) (hu : N n U=1)
    (he : 1<E θ U) (hx0 : x≠0) (hs : 0<(y+z)*(n*N n A)) (H : ℤ)
    (S : Finset ℤ) (hS : ∀ c ∈ S, c≠0) :
    ∀ᶠ k : ℕ in atTop, ∃ i : ℕ, i<4*(S.card+1) ∧
      H<rotDisc n x y z A U (k+2*i) ∧ rotMarker n x A U (k+2*i)≠0 ∧
      ∀ c ∈ S, ¬IsSquare (c*rotDisc n x y z A U (k+2*i)) :=
  block_escape _ _ _ ( (rotDisc_big hn hx hu he hx0 hs H).mono (fun _ h => h.1))
    (fun _ => rotDisc_stride hn hx hu he hx0 hs)
    (fun k => marker_block hn hx hu he hx0 A k (by decide : 0<2)) S hS

#print axioms rotDisc_stride
#print axioms common_square
#print axioms block_escape
#print axioms rotDisc_escape
end
end ThreeCubesResearch.IDShift
