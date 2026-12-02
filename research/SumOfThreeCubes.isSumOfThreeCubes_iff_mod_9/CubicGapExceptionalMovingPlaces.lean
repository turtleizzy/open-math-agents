import CubicGapExceptionalAuxiliaryLift
import CubicGapExceptionalExtraPlace

/-! Simultaneous normalized moving-cubic points with a nonsquare Hessian
in every collection of real and finite rational-prime boundary neighborhoods. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalMovingPlaces
open CubicGapExceptionalContraction CubicGapExceptionalParametrization CubicGapExceptionalPolarGerm
open CubicGapExceptionalGermPatch CubicGapExceptionalAuxiliaryLift CubicGapExceptionalCubicCriteria
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

def coords {K : Type*} [Field K] [CharZero K] (x y s t : ℚ) : K×K×K :=
  (((y/x:ℚ):K),((s/t:ℚ):K),0)

theorem boundary {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (a b c d k : ℤ) (x y s t : ℚ) (xn : x≠0) (tn : t≠0)
    (null : polar (a:ℚ) b c d s t x y=0) (reg : scalar (a:ℚ) b c d k x y s t 0≠0)
    (D : Set (K×K×K)) (op : IsOpen D) (mem : coords x y s t∈D) :
    (retr (a:K) b c d k ⁻¹' allowed D).Nonempty := by
  let φ := Rat.castHom K
  have fc (z : ℚ) : φ z=(z:K) := rfl
  apply hit _ _ _ _ _ (x:K) y s t _ _ _ _ _ op
  · simpa [coords] using mem
  · have h := congrArg φ null
    simpa [polar,φ] using h
  · have eqn : scalar (a:K) b c d k (x:K) y s t 0=φ (scalar (a:ℚ) b c d k x y s t 0) := by
      simp [scalar_zero,polar,φ]
    rw [eqn]; exact (map_ne_zero φ).mpr reg
  · exact_mod_cast xn
  · exact_mod_cast tn

def hval {K : Type*} [CommRing K] (a b c d k : ℤ) (X : Fin 4→K) :=
  let V := retr (a:K) b c d k X
  disc (a:K) b c d (V 2) (V 3)

theorem map_val {R K : Type*} [CommRing R] [CommRing K] (φ : R→+*K)
    (a b c d k : ℤ) (X : Fin 4→R) :
    φ (hval a b c d k X)=hval a b c d k (φ ∘ X) := by
  have h := map_retr φ (a:R) b c d k X
  simp only [map_intCast] at h
  have hz (i : Fin 4) := congrFun h i
  simp only [Function.comp_apply] at hz
  simp [hval,disc,hz,map_ofNat]

theorem cont_val {K : Type*} [NormedField K] (a b c d k : ℤ) : Continuous (@hval K _ a b c d k) := by
  have hr := continuous_retr (a:K) b c d k
  have co (i : Fin 4) := (continuous_apply i).comp hr
  unfold hval disc
  fun_prop (disch := exact co _)

def near (p : Nat.Primes) (a b c d k z : ℤ) : Set (Fin 4→ℚ_[p.1]) :=
  {X | ‖hval a b c d k X-(z:ℚ_[p.1])‖<1}

theorem near_open (p : Nat.Primes) (a b c d k z : ℤ) : IsOpen (near p a b c d k z) := by
  exact isOpen_lt ((cont_val ..).sub continuous_const).norm continuous_const

theorem pull_open {K : Type*} [NontriviallyNormedField K] (a b c d k : ℤ) (D : Set (K×K×K)) (op : IsOpen D) :
    IsOpen (retr (a:K) b c d k ⁻¹' allowed D) := (isOpen_allowed D op).preimage (continuous_retr ..)

theorem transfer {K : Type*} [Field K] [CharZero K] (a b c d k : ℤ) (X : Fin 4→ℚ)
    (U : Set (Fin 4→K))
    (h : (fun i => (X i:K))∈(retr (a:K) b c d k ⁻¹' U)) :
    (fun i => ((retr (a:ℚ) b c d k X i:ℚ):K))∈U := by
  let φ := Rat.castHom K
  have eqn := map_retr φ (a:ℚ) b c d k X
  simp only [map_intCast] at eqn
  change φ ∘ retr (a:ℚ) b c d k X∈U
  rw [eqn]; exact h

theorem simultaneous (a b c d k : ℤ) (az : a≠0) (kn : k≠0) (irr : Irreducible (P a b c d))
    (x y s t : ℚ) (xn : x≠0) (tn : t≠0) (null : polar (a:ℚ) b c d s t x y=0)
    (reg : scalar (a:ℚ) b c d k x y s t 0≠0)
    (S : Finset Nat.Primes) (D : Set (ℝ×ℝ×ℝ)) (E : (p : S)→Set (ℚ_[p.1.1]×ℚ_[p.1.1]×ℚ_[p.1.1]))
    (op : IsOpen D) (mem : coords x y s t∈D) (fo : ∀ p, IsOpen (E p)) (fm : ∀ p, coords x y s t∈E p) :
    ∃ W : Fin 4→ℚ, move (a:ℚ) b c d k W=0 ∧ ¬IsSquare (disc (a:ℚ) b c d (W 2) (W 3)) ∧
      (fun i => (W i:ℝ))∈allowed D ∧ ∀ p : S, (fun i => (W i:ℚ_[p.1.1]))∈allowed (E p) := by
  classical
  obtain ⟨q,large,_,I,ns⟩ := auxiliary a b c d k 1 (S.sup Subtype.val) az kn one_ne_zero irr
  have out : q∉S := fun h => (not_lt_of_ge (Finset.le_sup (f:=Subtype.val) h)) large
  let z := hval a b c d k I
  have nz : ¬IsSquare (z:ZMod q.1) := by
    change ¬IsSquare ((disc a b c d (retr a b c d k I 2) (retr a b c d k I 3):ℤ):ZMod q.1)
    simpa only [disc,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using ns
  let φ := Int.castRingHom ℚ_[q.1]
  have extra : (near q a b c d k z).Nonempty := by
    refine ⟨φ ∘ I,?_⟩
    change ‖hval a b c d k (φ ∘ I)-φ (hval a b c d k I)‖<1
    rw [map_val]; simp
  let V (p : S) := retr (a:ℚ_[p.1.1]) b c d k ⁻¹' allowed (E p)
  have vo (p : S) : IsOpen (V p) := pull_open a b c d k (E p) (fo p)
  have vh (p : S) : (V p).Nonempty := boundary a b c d k x y s t xn tn null reg _ (fo p) (fm p)
  obtain ⟨X,ar,hq,fin⟩ := CubicGapExceptionalExtraPlace.vector S q out (retr (a:ℝ) b c d k ⁻¹' allowed D)
    (near q a b c d k z) V (pull_open a b c d k D op)
    (boundary _ _ _ _ _ _ _ _ _ xn tn null reg _ op mem) (near_open ..) extra vo vh
  let W := retr (a:ℚ) b c d k X
  refine ⟨W,parametrizes (by exact_mod_cast kn) X,?_,transfer a b c d k X (allowed D) ar,
    fun p => transfer a b c d k X (allowed (E p)) (fin p)⟩
  · have eqv := map_val (Rat.castHom ℚ_[q.1]) a b c d k X
    have mq : ((hval a b c d k X:ℚ):ℚ_[q.1])=hval a b c d k (fun i => (X i:ℚ_[q.1])) := eqv
    apply fun hs => ne_square_padically q.1 z ((hval a b c d k X:ℚ):ℚ_[q.1]) nz (mq.symm ▸ hq) (hs.map (Rat.castHom ℚ_[q.1]))


#print axioms simultaneous
end ThreeCubesResearch.CubicGapExceptionalMovingPlaces
