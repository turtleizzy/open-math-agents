import Dec30AxesCut

/-! Short vectors at large powers on opposite axes cannot be parallel. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X Y i j : ℕ} {x y u v d : ℤ}

theorem scalar_bound (k : IsCoprime u v) (a : |d*u|≤ x) (c : |d*v|≤ x) : |d|≤ x := by
  obtain ⟨r,s,e⟩ := k
  have w : u≠0 ∨ v≠0 := by
    by_contra! h
    simp [h.1,h.2] at e
  rw [abs_mul] at a c
  rcases w with t|t
  · exact (le_mul_of_one_le_right (abs_nonneg d) (show 1≤ |u| from abs_pos.mpr t)).trans a
  · exact (le_mul_of_one_le_right (abs_nonneg d) (show 1≤ |v| from abs_pos.mpr t)).trans c

theorem combine {C : ℤ} (s : 0≤ C) (px : 0< X) (py : 0< Y)
    (a : |x|≤ C*(X:ℤ)^(2*m b)) (c : |x|≤ C*(Y:ℤ)^(2*m b)) :
    |x|≤ C*(↑(X*Y:ℕ):ℤ)^(m b) := by
  rw [Nat.cast_mul]
  rcases le_total X Y with h|h
  · rw [pow_mul,sq] at a
    exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)) _) s)
  · rw [pow_mul,sq] at c
    exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)) _) s)

theorem big_after {N k : ℕ} (hp : p.Prime) (h : p^(depth b)*N^(depth b)≤ X)
    (v : X≤ p^(depth b)*(p^k)^(depth b)) (bp : 0< depth b) : N≤ p^k :=
  (Nat.pow_le_pow_iff_left bp.ne').mp
    (le_of_mul_le_mul_left (h.trans v) (pow_pos hp.pos _))

theorem apart (f : Fixed n D A E T) (w : Twin D A E p ℓ) (l : Frozen b D A T)
    (pb : 0< b) : ∃ M : ℕ, ∀ i j : ℕ, M≤ p^i → ∀ x y u v : ℤ,
    (x≠0 ∨ y≠0) → (u≠0 ∨ v≠0) →
    Plane A T E b (p^i) x y → Plane A T E b (ℓ^j) u v →
    |x|≤((p:ℤ)^i)^(2*m b) → |y|≤((p:ℤ)^i)^(2*m b) →
    |u|≤((ℓ:ℤ)^j)^(2*m b) → |v|≤((ℓ:ℤ)^j)^(2*m b) → x*v≠y*u := by
  have hp := w.left.prime
  have hq := w.right.prime
  have pp := hp.pos
  have pq := hq.pos
  let C := (p:ℤ)^(depth b)+(ℓ:ℤ)^(depth b)
  have cp : 0< C := by unfold C;positivity
  have cl : (p:ℤ)^(depth b)≤ C := le_add_of_nonneg_right (by positivity)
  have cr : (ℓ:ℤ)^(depth b)≤ C := le_add_of_nonneg_left (by positivity)
  obtain ⟨N,z⟩ := no_tiny f w l pb (show 1≤ C from cp)
  let r := p^(depth b)*N^(depth b)
  refine ⟨r,fun i j a x y u v xy uv left right ax ay au av h => ?_⟩
  obtain ⟨d,e,g,dn,k,rfl,rfl⟩ := primitive xy
  have aa : u*g=v*e := by
    apply mul_left_cancel₀ dn
    linear_combination -h
  obtain ⟨d',rfl,rfl⟩ := content k aa
  have dn' : d'≠0 := by rintro rfl;simp at uv
  have bd := (scale_eqs pb).1
  have pm : 0< m b := by unfold depth at bd;omega
  rw [←Nat.cast_pow] at ax ay au av
  obtain ⟨i',ii,fl,xl,yl⟩ := cut f pm hp rfl dn (scalar_bound k ax ay) left ax ay
  obtain ⟨j',_,fr,xr,yr⟩ := cut f pm hq rfl dn' (scalar_bound k au av) right au av
  have al := big_after (N:=N) hp a ii bd
  have er : e≠0 ∨ g≠0 := by by_contra! he;simp [he.1,he.2] at xy
  have co := ((Nat.coprime_primes hp hq).mpr w.apart).pow i' j'
  apply z (p^i'*ℓ^j') (al.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    ⟨i',j',rfl⟩ e g er _ _ (fl.join f (by positivity) (by positivity) co fr)
  · apply combine cp.le (by positivity) (by positivity)
    · rw [Nat.cast_pow]
      exact xl.trans (mul_le_mul_of_nonneg_right cl (by positivity))
    · rw [Nat.cast_pow]
      exact xr.trans (mul_le_mul_of_nonneg_right cr (by positivity))
  · apply combine cp.le (by positivity) (by positivity)
    · rw [Nat.cast_pow]
      exact yl.trans (mul_le_mul_of_nonneg_right cl (by positivity))
    · rw [Nat.cast_pow]
      exact yr.trans (mul_le_mul_of_nonneg_right cr (by positivity))

#print axioms apart

end ThreeCubesResearch.Axes
