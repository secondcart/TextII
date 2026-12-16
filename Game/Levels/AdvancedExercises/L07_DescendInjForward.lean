import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 7
Title "商型上の単射性から同値関係を得る"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

写像が同じ値を取る元を同値類で区別できないことを示します。
"

/-- 商型上の単射性から同値関係を得る。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  Hint (strict := true) "任意の二元と値の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "値の等号を商型上の写像についての等号に直します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : TextII.descend {s} {f} {h} (TextII.projection {s} {a}) = TextII.descend {s} {f} {h} (TextII.projection {s} {b}) := {hab}`"
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  Hint (strict := true) "単射性で同値類の等号を得ます。途中で使う `TextII.projection {s} {a} = TextII.projection {s} {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hq := {hf} {he}`"
  have hq := hf he
  Hint (strict := true) "代表元の同値関係に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.exact {hq}`"
  exact Quotient.exact hq

NewTheorem TextII.reviewDescendMk

Conclusion "
### 証明を振り返る
出力の等しい二元を商に送れば、誘導写像での値も一致します。誘導写像が単射なら類が等しく、したがって代表元は同値です。
"
