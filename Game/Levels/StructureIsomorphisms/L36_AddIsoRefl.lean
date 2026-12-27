import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 36
Title "加法同型関係の反射性"

Introduction "
二つの型の間に加法同型が存在することを、型どうしの関係として考えます。まず自分自身への加法同型には何を使えますか。

`TextII.AddIsoExists α β` は、`α ≃+ β` に少なくとも一つ元があるという命題です。
"

/-- 加法同型関係の反射性。 -/
Statement (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  Hint "同じ型の元をそのまま返す加法同型を `AddEquiv.refl` で作りましょう。"
  Hint (hidden := true) "入力例　`exact ⟨AddEquiv.refl {α}⟩`"
  exact ⟨AddEquiv.refl α⟩

NewDefinition TextII.AddIsoExists
NewTheorem TextII.sameSizeNotOrder AddEquiv.refl

Conclusion "
### 証明を振り返る
恒等写像は全単射で、どの和もそのまま返します。したがって加法同型が存在するという関係には反射性があります。
"
