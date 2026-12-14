import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 27
Title "自然数の例：A₀ は0だけ"

Introduction "Lean の自然数は0始まりです。教科書の正の自然数の例を1だけずらしています。"

/-- 自然数の例：A₀ は0だけ。 -/
Statement : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の自然数 a を取ります。"
  intro a
  Hint "出発点と一点集合の定義を展開します。"
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  Hint "同値を二方向に分けます。"
  constructor
  Hint "a に前の自然数がないと仮定します。"
  intro h
  Hint "a が0でないと仮定します。"
  by_contra hn
  Hint "前の自然数が存在することを示せば矛盾します。"
  apply h
  Hint "a-1 を選び、後続が a になることを示します。"
  exact ⟨a - 1, by omega⟩
  Hint "a=0 と原像の存在を仮定します。"
  intro h ha
  Hint "後続が a となる b を取り出します。"
  rcases ha with ⟨b, hb⟩
  Hint "後続が0になることはないので矛盾します。"
  omega

NewTheorem TextII.schroederBernstein

Conclusion "ここで証明した内容を次の問題でも利用します。"
