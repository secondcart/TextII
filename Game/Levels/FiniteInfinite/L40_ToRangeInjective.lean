import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 40
Title "像へ制限しても単射"

Introduction "
第25問で、終域を像に限ると全射になることを示しました。元の f が単射なら、その性質も保たれるでしょうか。像の元の等式から値の等式を取り出してみましょう。
"

/-- 像へ制限しても単射。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  Hint "入力と像での等号を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "元の写像の単射性を適用します。"
  Hint (hidden := true) "入力例　`apply {hf}`"
  apply hf
  Hint "部分型の等号から値の等号を取り出します。"
  Hint (hidden := true) "入力例　`exact congrArg Subtype.val {hab}`"
  exact congrArg Subtype.val hab

NewTheorem TextII.triplePairNoEquiv

Conclusion "
### 紙の証明
終域を像に限った写像で、二つの出力が等しいとします。所属の証明を外しても値は等しいので、もとの f でも二つの出力は等しくなります。f が単射であることから入力は一致します。
"
