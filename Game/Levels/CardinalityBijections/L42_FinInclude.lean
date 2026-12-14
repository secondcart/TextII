import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 42
Title "有限型の大小：番号の包含写像"

Introduction "m≤n なら Fin m の元は同じ番号で Fin n に送れます。"

/-- 有限型の大小：番号の包含写像。 -/
Statement {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  Hint "二つの番号の出力が等しいと仮定します。"
  intro a b hab
  Hint "Fin の等号を番号の等号に帰着します。"
  apply Fin.ext
  Hint "`congrArg` に Fin n の元から番号を取り出す写像 `fun x : Fin n => x.val` を渡します。等しいと仮定した出力は Fin n の元です。"
  exact congrArg (fun x : Fin n => x.val) hab

NewTheorem TextII.sizeIffMutual
NewDefinition TextII.finInclude

Conclusion "ここで証明した内容を次の問題でも利用します。"
