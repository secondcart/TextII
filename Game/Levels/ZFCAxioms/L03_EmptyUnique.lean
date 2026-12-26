import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 3
Title "空の対象は二つあっても一致する"

Introduction "
第1問の外延性だけで、空集合についてどこまで分かるでしょうか。`TextII.EmptySpec E A` は「どの対象も `A` に属さない」という条件です。
"

/-- 空の対象は二つあっても一致する。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  Hint "二つの対象に外延性を適用して、所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`apply {hExt} {A} {B}`"
  apply hExt A B
  Hint "どちらの側の元かをまだ決めずに、調べる対象を固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "所属を一方から他方へ移す二つの向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "含意の左側にある所属を仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "`{hx}` は空性 `{hA}` に反します。矛盾から目的の所属を導きましょう。"
  Hint (hidden := true) "入力例　`exact False.elim ({hA} {x} {hx})`"
  exact False.elim (hA x hx)
  -- 第4手と共通のヒント（変数名はゴールに合わせて表示）
  intro hx
  -- 第5手と共通のヒント（変数名はゴールに合わせて表示）
  exact False.elim (hB x hx)

NewDefinition TextII.EmptySpec

NewTheorem TextII.emptyUnique
DisabledTheorem TextII.emptyUnique

Conclusion "
### 証明を振り返る
どんな `x` でも、`x ∈ A` を仮定すれば `A` が空であることに反し、`x ∈ B` でも同様です。したがって二つの所属は同値で、外延性から `A = B` です。ここで分かったのは一意性です。空の対象の存在は第16問で扱います。
"
