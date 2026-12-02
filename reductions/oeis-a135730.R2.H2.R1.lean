import OMAReductions.R_oeis_a135730_R2

/-! Forward descent and a smaller predecessor reduce the positive starting
values for the 3x-1 map to two classes modulo twelve. -/

namespace OMA.R_oeis_a135730_R2_H2_R1
open OMA.S_oeis_a135730

private theorem backward {n : ℕ} (h : ∃ k : ℕ, threexMinusOne^[k] (threexMinusOne n) = 1 ∨
    threexMinusOne^[k] (threexMinusOne n) = 5 ∨ threexMinusOne^[k] (threexMinusOne n) = 17) :
    ∃ k : ℕ, threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem forward {n : ℕ} (h : ∃ k : ℕ, threexMinusOne^[k] n = 1 ∨
    threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17) :
    ∃ k : ℕ, threexMinusOne^[k] (threexMinusOne n) = 1 ∨
    threexMinusOne^[k] (threexMinusOne n) = 5 ∨ threexMinusOne^[k] (threexMinusOne n) = 17 := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | succ k => exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩
  | zero =>
    change n = 1 ∨ n = 5 ∨ n = 17 at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨17, by decide⟩

def H1 : Prop := ∀ n : ℕ, n % 12 = 5 → ∃ k : ℕ,
  threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

def H2 : Prop := ∀ n : ℕ, n % 12 = 9 → ∃ k : ℕ,
  threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

theorem main : H1 → H2 → OMA.R_oeis_a135730_R2.H2 := by
  intro h5 h9 n hn
  suffices all : ∀ m : ℕ, 0 < m → ∃ k : ℕ,
      threexMinusOne^[k] m = 1 ∨ threexMinusOne^[k] m = 5 ∨ threexMinusOne^[k] m = 17 by
    exact all n (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases he : m % 2 = 0
    · apply backward
      rw [threexMinusOne, if_neg (by omega : ¬ m % 2 = 1)]
      exact ih _ (by omega) (by omega)
    by_cases h3 : m % 4 = 3
    · apply backward; apply backward; apply backward
      have odd : m % 2 = 1 := by omega
      simp only [threexMinusOne, if_pos odd]
      have even₁ : ¬ (3*m-1) % 2 = 1 := by omega
      have even₂ : ¬ ((3*m-1)/2) % 2 = 1 := by omega
      simp only [if_neg even₁, if_neg even₂]
      exact ih _ (by omega) (by omega)
    by_cases h₅ : m % 12 = 5
    · exact h5 m h₅
    by_cases h₉ : m % 12 = 9
    · exact h9 m h₉
    by_cases h₁ : m = 1
    · exact ⟨0, Or.inl h₁⟩
    let a := (2*m+1)/3
    have hr : m % 12 = 1 := by omega
    have hₐ : a % 2 = 1 := by dsimp [a]; omega
    have hstep : threexMinusOne a = 2*m := by
      rw [threexMinusOne, if_pos hₐ]; dsimp [a]; omega
    have ret : threexMinusOne (threexMinusOne a) = m := by
      rw [hstep, threexMinusOne, if_neg (by omega)]; omega
    rw [← ret]
    exact forward (forward (ih a (by dsimp [a]; omega) (by dsimp [a]; omega)))

end OMA.R_oeis_a135730_R2_H2_R1
