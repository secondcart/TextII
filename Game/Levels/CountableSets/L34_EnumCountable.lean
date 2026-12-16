import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 34
Title "全射による列挙から可算性"

Introduction "全射による列挙から可算性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射による列挙から可算性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  Hint "最初に現れる番号への単射を利用します。"
  Hint (hidden := true) "入力例：`exact Function.Injective.countable (TextII.firstIndexInj e he)`。変数名は画面に合わせてください。"
  exact Function.Injective.countable (TextII.firstIndexInj e he)

NewTheorem TextII.firstIndexInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 最初に現れる番号への単射を利用します。 Lean：`exact Function.Injective.countable (TextII.firstIndexInj e he)`"
