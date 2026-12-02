import UniformFirstPath

/-! Specialization of the actual first endpoint at an arbitrary cube-related
target, including the scaling of its fourth coordinate. -/
namespace ThreeCubesResearch.FirstPathCongruence
open CubicPath UniformProjection UniformFirstPath

private theorem horner {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n x a : R) (cs : List ℤ) :
    φ (cs.foldl (fun (b : R) (k : ℤ) => b*(n*x^3)+k) a)=
      cs.foldl (fun (b : S) (k : ℤ) => b*(φ n*(φ x)^3)+k) (φ a) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp [List.foldl_cons,ih]

private theorem map_seed {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n x : R) (j : ℕ) :
    φ ∘ seedAt n j x=seedAt (φ n) j (φ x) := by
  funext i
  by_cases h : i=3 <;> simp [seedAt,h,horner]

private theorem map_rich {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n x : R) : φ ∘ richAt n x=richAt (φ n) (φ x) := by
  funext i; fin_cases i <;> simp [richAt,map_ofNat]

private theorem map_tan {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n b : R) (P : Point R) :
    φ ∘ tanAt n P b=tanAt (φ n) (φ ∘ P) (φ b) := by
  funext i; fin_cases i <;> simp [tanAt,mix,map_ofNat]

private theorem map_chord {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : R) (P Q : Point R) :
    φ ∘ chord n P Q=chord (φ n) (φ ∘ P) (φ ∘ Q) := by
  funext i; simp [chord,mix]

theorem actual_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n x : R) (j : Fin 14) :
    φ ∘ actual n j x=actual (φ n) j (φ x) := by
  have hs (x : R) (i : Fin 4) := congrFun (map_seed φ n x (seedIndex j)) i
  simp only [Function.comp_apply] at hs
  by_cases h6 : seedIndex j=6
  · have h0 : seedIndex j≠0 := by omega
    simp only [actual,if_pos h6,if_neg h0,map_chord,map_seed]
    by_cases hj : j=8
    · simp only [if_pos hj]
      congr 1
      funext i; fin_cases i <;> simp [hs]
    · simp only [if_neg hj]
      congr 1
      funext i; fin_cases i <;> simp [hs]
  · by_cases h0 : seedIndex j=0 <;> by_cases h2 : tangents j=2 <;> by_cases h1 : tangents j=1
    all_goals simp [actual,h6,h0,h2,h1,map_seed,map_rich,map_tan,map_ofNat]

private theorem seed_scale {R : Type*} [CommRing R] (n h x : R) (j : ℕ) :
    seedAt n j (h*x)=twist h (seedAt (n*h^3) j x) := by
  have e : n*(h*x)^3=n*h^3*x^3 := by ring
  funext i
  fin_cases i <;> simp [seedAt,twist,e] <;> ring

private theorem rich_scale {R : Type*} [CommRing R] (n h x : R) :
    richAt n (h*x)=twist h (richAt (n*h^3) x) := by
  funext i; fin_cases i <;> simp [richAt,twist] <;> ring

private theorem tan_scale {R : Type*} [CommRing R] (n h b : R) (P : Point R) :
    tanAt n (twist h P) b=twist h (tanAt (n*h^3) P b) := by
  funext i; fin_cases i <;> simp [tanAt,twist,mix] <;> ring

private theorem chord_scale {R : Type*} [CommRing R] (n h : R) (P Q : Point R) :
    chord n (twist h P) (twist h Q)=twist h (chord (n*h^3) P Q) := by
  have law (a b : Point R) : mix n (twist h a) (twist h b)=mix (n*h^3) a b := by
    simp [mix,twist]; ring
  funext i
  simp only [chord,law]
  fin_cases i <;> simp [twist,chord] <;> ring

theorem actual_scale {R : Type*} [CommRing R] (n h x : R) (j : Fin 14) :
    actual n j (h*x)=twist h (actual (n*h^3) j x) := by
  by_cases h6 : seedIndex j=6
  · have h0 : seedIndex j≠0 := by omega
    simp only [actual,if_pos h6,if_neg h0]
    rw [show (chordScale j:R)*(h*x)=h*((chordScale j:R)*x) by ring,seed_scale,seed_scale]
    let v := seedAt (n*h^3) (seedIndex j) ((chordScale j:R)*x)
    by_cases hj : j=8
    · rw [if_pos hj,if_pos hj]
      change chord n _ ![twist h v 1,twist h v 2,twist h v 0,twist h v 3]=_
      rw [show ![twist h v 1,twist h v 2,twist h v 0,twist h v 3]=
          twist h ![v 1,v 2,v 0,v 3] by funext i; fin_cases i <;> rfl,chord_scale]
    · rw [if_neg hj,if_neg hj]
      change chord n _ ![twist h v 0,twist h v 2,twist h v 1,twist h v 3]=_
      rw [show ![twist h v 0,twist h v 2,twist h v 1,twist h v 3]=
          twist h ![v 0,v 2,v 1,v 3] by funext i; fin_cases i <;> rfl,chord_scale]
  · by_cases h0 : seedIndex j=0 <;> by_cases h2 : tangents j=2 <;> by_cases h1 : tangents j=1
    all_goals simp [actual,h6,h0,h2,h1,seed_scale,rich_scale,tan_scale]

/-- Cube-related targets modulo M give equal numerator residues and the
denominator residue is multiplied by the same unit h used on the parameter. -/
theorem actual_modEq {M : ℕ} {n r h : ℤ} (hn : n*h^3≡r [ZMOD (M:ℤ)])
    (x : ℤ) (j : Fin 14) (i : Fin 4) :
    actual n j (h*x) i ≡ twist h (actual r j x) i [ZMOD (M:ℤ)] := by
  have e : ((n*h^3:ℤ):ZMod M)=(r:ZMod M) := (ZMod.intCast_eq_intCast_iff ..).2 hn
  have eq : ∀ l, ((actual (n*h^3) j x l:ℤ):ZMod M)=((actual r j x l:ℤ):ZMod M) := by
    intro l
    let φ := Int.castRingHom (ZMod M)
    exact (congrFun (actual_map φ (n*h^3) x j) l).trans
      ((congrArg (fun a => actual a j (x:ZMod M) l) e).trans
        (congrFun (actual_map φ r x j) l).symm)
  rw [actual_scale]
  apply (ZMod.intCast_eq_intCast_iff ..).1
  fin_cases i <;> simp [twist,eq]

#print axioms actual_modEq
end ThreeCubesResearch.FirstPathCongruence
