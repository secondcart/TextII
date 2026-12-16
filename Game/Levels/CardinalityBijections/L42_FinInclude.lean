import Game.Doc.Support
import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 42
Title "有限型の大小：番号の包含写像"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

m≤n なら Fin m の元は同じ番号で Fin n に送れます。
"

/-- 有限型の大小：番号の包含写像。 -/
Statement {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  Hint (strict := true) "二つの番号の出力が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "Fin の等号を番号の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Fin.ext`"
  apply Fin.ext
  Hint (strict := true) "必要な仮定をそろえて使えば、結論が目標と一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun x : Fin {n} => x.val) {hab}`"
  exact congrArg (fun x : Fin n => x.val) hab

NewTheorem TextII.sizeIffMutual Fin.ext
NewDefinition TextII.finInclude

Conclusion "
### 証明を振り返る
m ≤ n なら m 未満の番号は n 未満でもあります。番号の値をそのまま使う写像で、小さい番号の型を大きいほうに埋め込めます。
"
