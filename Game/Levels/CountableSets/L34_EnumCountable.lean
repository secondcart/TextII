import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 34
Title "全射による列挙から可算性"

Introduction "全射による列挙から可算性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射による列挙から可算性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  Hint "最初に現れる番号への単射を利用します。"
  exact Function.Injective.countable (TextII.firstIndexInj e he)

NewTheorem TextII.firstIndexInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
