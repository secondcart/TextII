import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 42
Title "有限型の大小：番号の包含写像"

Introduction "m≤n なら Fin m の元は同じ番号で Fin n に送れます。"

/-- 有限型の大小：番号の包含写像。 -/
Statement {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  Hint "二つの番号の出力が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "Fin の等号を番号の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Fin.ext`。変数名は画面に合わせてください。"
  apply Fin.ext
  Hint "に Fin n の元から番号を取り出す写像  を渡します。等しいと仮定した出力は Fin n の元です。"
  Hint (hidden := true) "`congrArg` に Fin n の元から番号を取り出す写像 `fun x : Fin n => x.val` を渡します。等しいと仮定した出力は Fin n の元です。"
  exact congrArg (fun x : Fin n => x.val) hab

NewTheorem TextII.sizeIffMutual
NewDefinition TextII.finInclude

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの番号の出力が等しいと仮定します。 Lean：`intro a b hab`\n2. 結論を導く定理の前提を新たな目標とする。 Fin の等号を番号の等号に帰着します。 Lean：`apply Fin.ext`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact congrArg (fun x : Fin n => x.val) hab`"
