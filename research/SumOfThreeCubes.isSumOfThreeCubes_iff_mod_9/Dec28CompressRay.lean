import Dec28CompressBase

/-! Lift a linear term plus a multiple of a congruence-preserving function. -/
namespace ThreeCubesResearch.Compress

variable {p d : ℤ}

theorem onto (hd : IsCoprime p d) (H : ℤ → ℤ)
    (h : ∀ {m x y : ℤ}, x ≡ y [ZMOD m] → H x ≡ H y [ZMOD m])
    (n : ℤ) (k : ℕ) : ∃ x : ℤ, d*x+p*H x ≡ n [ZMOD p^k] := by
  obtain ⟨u,v,uv⟩ := hd
  induction k with
  | zero => exact ⟨0,by simp [Int.modEq_iff_dvd]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨c,hc⟩ := hx.dvd
    let y := x+p^k*c*v
    have hy : x ≡ y [ZMOD p^k] := Int.modEq_iff_dvd.mpr ⟨c*v,by unfold y;ring⟩
    obtain ⟨w,hw⟩ := (h hy).dvd
    refine ⟨y,Int.modEq_iff_dvd.mpr ⟨c*u-w,?_⟩⟩
    unfold y at hw ⊢
    linear_combination hc-p*hw-p^k*c*uv

def part (f g x : ℤ) := x^2*(f+g*x)
def base (p c f g x : ℤ) := c*x+p*part f g x
def side (m h x r : ℤ) := (m*x-1)*r*(1+h*r)
def step (p c f g m h u w x : ℤ) :=
  u*base p c f g x - p*w*side m h x (base p c f g x) ^ 3

theorem onto_step {u c : ℤ} (hd : IsCoprime p (u*c)) (f g m h w n : ℤ) (k : ℕ) :
    ∃ x : ℤ, step p c f g m h u w x ≡ n [ZMOD p^k] := by
  let H := fun x => u*part f g x-w*side m h x (base p c f g x)^3
  have e : ∀ {b x y : ℤ}, x ≡ y [ZMOD b] → H x ≡ H y [ZMOD b] := by
    intro b x y he
    have a : part f g x ≡ part f g y [ZMOD b] :=
      (he.pow 2).mul ((Int.ModEq.refl f).add (he.mul_left g))
    have r := (he.mul_left c).add (a.mul_left p)
    have v := (((he.mul_left m).sub (Int.ModEq.refl 1)).mul r).mul
      ((Int.ModEq.refl 1).add (r.mul_left h))
    exact (a.mul_left u).sub ((v.pow 3).mul_left w)
  obtain ⟨x,hx⟩ := onto hd H e n k
  refine ⟨x,?_⟩
  rw [show step p c f g m h u w x=u*c*x+p*H x by unfold step H base;ring]
  exact hx

#print axioms onto_step

end ThreeCubesResearch.Compress
