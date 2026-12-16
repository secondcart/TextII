import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 32
Title "最初の番号の最小性"

Introduction "最初の番号の最小性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 最初の番号の最小性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  Hint "等号条件の決定可能性を用意します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.firstIndex`。変数名は画面に合わせてください。"
  unfold TextII.firstIndex
  Hint "条件を満たす任意の番号は最初の番号以上です。"
  Hint (hidden := true) "入力例：`exact Nat.find_min' (he a) hn`。変数名は画面に合わせてください。"
  exact Nat.find_min' (he a) hn

NewTheorem Nat.find_min' TextII.firstIndexSpec

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 等号条件の決定可能性を用意します。 Lean：`classical`\n2. 定義を展開する。 定義を展開します。 Lean：`unfold TextII.firstIndex`\n3. 得られた証明を現在の結論に適用する。 条件を満たす任意の番号は最初の番号以上です。 Lean：`exact Nat.find_min' (he a) hn`"
