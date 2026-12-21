import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 28
Title "同じ値を取る入力の同値関係"

Introduction "
今度は写像 f から同値関係を作ります。`TextII.fiberSetoid f` では、入力 a と b が同じ類に入るかどうかを、どの二つの値で判定しますか。
"

/-- 同じ値を取る入力の同値関係。 -/
Statement {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  Hint "{f} で作った同値関係では、何を比べるのでしたか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.fiberSetoid
NewTheorem TextII.projectionInjectiveIff

Conclusion "
### 証明を振り返る
f の値が等しいという関係は、出力の等号から反射性・対称性・推移性を受け継ぎます。一つの類には同じ出力の入力がすべて集まります。
"
