import Dec29ICNItems

/-! Lifting all residue polynomials with a remainder tending to zero
after division by the coordinate. -/
namespace ThreeCubesResearch.ICN.Part
open Polynomial Filter Topology
variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
  {θ : K} {a b u : R} {h d n : ℚ} {E : ℕ → R →+* ℝ} {G : R →+* K[X]}
  {L : ℕ → ℝ}

theorem quotient_zero {f g : ℕ → ℝ} {v w : ℝ} (e : Tendsto L atTop atTop)
    (p : Track L f v) (q : Track L g w) (h : v < w) :
    Tendsto (fun i => f i / g i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq := (Track.const hε.ne' L).mul q
  have t := hq.exceeds p e (by linarith)
  filter_upwards [t,q.nz] with i hi hg
  rw [Real.dist_eq,sub_zero,abs_div]
  rw [abs_mul,abs_of_pos hε] at hi
  exact (div_lt_iff₀ (abs_pos.mpr hg)).mpr (by linarith [abs_nonneg (f i)])

def Small (E : ℕ → R →+* ℝ) (b p : R) : Prop :=
  Tendsto (fun i => E i p / E i b) atTop (𝓝 0)

def Piece (E : ℕ → R →+* ℝ) (G : R →+* K[X]) (b : R) (D : ℕ) (c : K) : Prop :=
  ∃ p : R, Small E b p ∧ (G p).natDegree ≤ D ∧ (G p).coeff D = c

def Full (E : ℕ → R →+* ℝ) (G : R →+* K[X]) (b : R) : Prop :=
  ∀ f : K[X], ∃ p : R, Small E b p ∧ G p = f

omit [Algebra ℚ R] [CharZero K] in
theorem Piece.add {D : ℕ} {x y : K} (p : Piece E G b D x) (q : Piece E G b D y) :
    Piece E G b D (x+y) := by
  obtain ⟨u,hu,du,cu⟩ := p
  obtain ⟨v,hv,dv,cv⟩ := q
  unfold Small at *
  exact ⟨u+v,by simpa only [Small,map_add,add_div,zero_add] using hu.add hv,
    by rw [map_add];exact natDegree_add_le _ _ |>.trans (max_le du dv),
    by rw [map_add,coeff_add,cu,cv]⟩

def Tops (E : ℕ → R →+* ℝ) (L : ℕ → ℝ) (G : R →+* K[X]) (θ : K) : Prop :=
  ∀ D Y : ℤ, 0 ≤ D →
    ∃ (P : R) (w : ℝ), w < 1 ∧ Head θ (G P) D Y ∧ Track L (fun i => E i P) w

theorem Tops.piece (p : Tops E L G θ) (e : Tendsto L atTop atTop)
    (hb : Track L (fun i => E i b) 1)
    (D : ℕ) (Y : ℤ) (c : ℚ) : Piece E G b D ((c:K)*θ^Y) := by
  obtain ⟨u,_,hw,hu,ht⟩ := p D Y (Int.natCast_nonneg _)
  obtain ⟨v,hv⟩ := hu.lead
  have vn : v≠0 := by
    intro hz
    exact (leadingCoeff_ne_zero.mpr hu.nz) (by simpa [hz] using hv)
  have hd : (G u).natDegree=D := by exact_mod_cast hu.deg
  have t := quotient_zero e ht hb hw
  let r := c/v
  refine ⟨algebraMap ℚ R r * u,?_,?_,?_⟩
  · unfold Small
    simpa [mul_div_assoc] using t.const_mul (r:ℝ)
  · have g : G (algebraMap ℚ R r * u) = C (r:K)*G u := by simp
    rw [g]
    exact (natDegree_C_mul_le _ _).trans hd.le
  have g : G (algebraMap ℚ R r * u) = C (r:K)*G u := by simp
  rw [g,coeff_C_mul,←hd,coeff_natDegree,hv,←mul_assoc]
  simp [r,vn]

omit [Algebra ℚ R] [CharZero K] in
theorem full_of_pieces (t : ∀ D c, Piece E G b D c) :
    Full E G b := by
  intro f
  induction f using WellFounded.induction (measure (fun p : K[X] => p.natDegree)).wf with
  | h f ih =>
    obtain ⟨p,hp,dp,cp⟩ := t f.natDegree (f.coeff f.natDegree)
    by_cases k : f-G p=0
    · exact ⟨p,hp,(sub_eq_zero.mp k).symm⟩
    have h : (f-G p).natDegree < f.natDegree := by
      have l := (natDegree_sub_le f (G p)).trans (max_le le_rfl dp)
      apply lt_of_le_of_ne l
      intro eq
      apply (leadingCoeff_ne_zero.mpr k)
      rw [←coeff_natDegree,eq,coeff_sub,cp,sub_self]
    obtain ⟨q,hq,gq⟩ := ih (f-G p) h
    unfold Small at *
    exact ⟨p+q,by simpa only [Small,map_add,add_div,zero_add] using hp.add hq,
      by rw [map_add,gq]; ring⟩

theorem full_residue (p : Relation a b u h d) (t : θ ≠ 0)
    (hh : h≠0) (hd : d≠0) (ht : θ^3=(n:K))
    (e : Tendsto L atTop atTop)
    (ha : Track L (fun i => E i a) rho) (hb : Track L (fun i => E i b) 1)
    (ga : G a=C θ) (gb : G b=0) (gu : G u=X)
    (basis : ∀ c : K, ∃ i j l : ℚ, (i:K)+j*θ+l*θ^2=c) :
    Full E G b := by
  have r : Tops E L G θ := residue_top p t hh hd ht e ha hb ga gb gu
  apply full_of_pieces
  intro D c
  obtain ⟨i,j,l,rfl⟩ := basis c
  simpa using ((r.piece e hb D 0 i).add (r.piece e hb D 1 j)).add (r.piece e hb D 2 l)

#print axioms quotient_zero
#print axioms full_residue
end ThreeCubesResearch.ICN.Part
