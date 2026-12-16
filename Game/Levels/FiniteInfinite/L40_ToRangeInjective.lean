import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 40
Title "像へ制限しても単射"

Introduction "
有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

元の写像が単射なら、終域を像にしても単射性は維持されます。
"

/-- 像へ制限しても単射。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  Hint (strict := true) "入力と像での等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "元の写像の単射性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hf}`"
  apply hf
  Hint (strict := true) "部分型の等号から値の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun y : Set.range {f} => y.val) {hab}`"
  exact congrArg (fun y : Set.range f => y.val) hab

NewTheorem TextII.triplePairNoEquiv

Conclusion "
### 紙の証明
像に値を取る写像で二つの値が等しいとする。所属の証明を忘れても値は等しいままであり、元の写像 f の出力が等しくなる。f の単射性から入力が一致する。
"
