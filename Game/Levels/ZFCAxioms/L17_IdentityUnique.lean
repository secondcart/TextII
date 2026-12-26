import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 17
Title "恒等対応の値は一つに決まる"

Introduction "
分出では元を選別しました。置換では各元に値を対応させ、その値を集めます。一番簡単な対応 `y = x` で、入力を一つ決めると値は何通りありますか。
"

/-- 恒等対応の値は一つに決まる。 -/
Statement {U : Type*} (x : U) : ∃! y : U, y = x := by
  Hint "反射律で条件が成立する候補を選び、一意性を残します。"
  Hint (hidden := true) "入力例　`refine ⟨{x}, rfl, ?_⟩`"
  refine ⟨x, rfl, ?_⟩
  Hint "同じ条件を満たす別の値と、その条件の証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint "候補が一致するというゴールは、どの仮定に現れていますか。"
  Hint (hidden := true) "入力例　`exact {hy}`"
  exact hy

NewTheorem TextII.identityUnique
DisabledTheorem TextII.identityUnique

Conclusion "
### 証明を振り返る
`x` 自身が条件を満たし、条件を満たす `y` は必ず `x` に等しくなります。`∃!` の存在と一意性を同じ等式から証明できました。
"
