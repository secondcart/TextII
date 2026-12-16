import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 31
Title "最初の番号に対応する値"

Introduction "最初の番号に対応する値。各段階で仮定とゴールの対応を確認しましょう。"

/-- 最初の番号に対応する値。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  Hint "等号条件の決定可能性を古典論理で用意します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "最初の番号をNat.findに展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.firstIndex`。変数名は画面に合わせてください。"
  unfold TextII.firstIndex
  Hint "最小の番号も指定された値を取ります。"
  Hint (hidden := true) "入力例：`exact Nat.find_spec (he a)`。変数名は画面に合わせてください。"
  exact Nat.find_spec (he a)

NewDefinition TextII.firstIndex
NewTheorem Nat.find_spec TextII.pairsCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 等号条件の決定可能性を古典論理で用意します。 Lean：`classical`\n2. 定義を展開する。 最初の番号をNat.findに展開します。 Lean：`unfold TextII.firstIndex`\n3. 得られた証明を現在の結論に適用する。 最小の番号も指定された値を取ります。 Lean：`exact Nat.find_spec (he a)`"
