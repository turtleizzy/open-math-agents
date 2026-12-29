import Dec29StrideFit
import Dec29StrideRecover

/-! Equivalence with one sequence of short coherent representatives at twice the precision. -/
namespace ThreeCubesResearch.Stride

open XS

def Coherent (T : ℕ → Vec) : Prop :=
  ∀ j i, (modulus j:ℤ) ∣ T (j+1) i-T j i

theorem recover {T : ℕ → Vec} {n : ℤ}
    (c : Coherent T) (b : Slim T) (d : Double T n) : Represented n := by
  classical
  unfold Coherent at c
  choose v hv using c
  have next (j : ℕ) : T (j+1) = T j + (modulus j:ℤ) • v j := by
    ext i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (hv j i)
  let s : Path := ⟨T,v,fun j => modulus j,next⟩
  exact (Slim.precise (s:=s) b (fun _ => rfl) d).recover

theorem constant_slim (u : Vec) : Slim (fun _ => u) := by
  obtain ⟨l,g⟩ := height (u 0)
  obtain ⟨m,h⟩ := height (u 1)
  obtain ⟨r,t⟩ := height (u 2)
  have q : Width (l+m+r) u := by
    intro i
    fin_cases i
    · exact g.mono (by omega)
    · exact h.mono (by omega)
    · exact t.mono (by omega)
  intro c _
  refine ⟨l+m+r,?_⟩
  intro j le i
  have e : (2:ℤ)^j ≤ modulus j := by exact_mod_cast Nat.le_of_dvd (modulus_pos j) (dyadic j)
  exact le_trans ((q i).mono le) (e.trans (le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ (by decide))))

theorem criterion (n : ℤ) :
    Represented n ↔ ∃ T : ℕ → Vec, Coherent T ∧ Slim T ∧ Double T n := by
  constructor
  · rintro ⟨x,y,z,e⟩
    refine ⟨fun _ => ![x,y,z],fun j i => by simp,constant_slim _,0,fun j _ => ?_⟩
    simp [cube,e]
  rintro ⟨T,c,b,d⟩
  exact recover c b d

#print axioms recover
#print axioms criterion

end ThreeCubesResearch.Stride
