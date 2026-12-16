import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 22
Title "像と和集合"

Introduction "
像の場合は存在量化と選言を組み替えます。逆像の場合と違い、定義を展開するだけでは終わりません。
"

/-- 像と和集合。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "同値を二方向に分けます。最初は `{y} ∈ {f} '' ({S} ∪ {T}) → {y} ∈ {f} '' {S} ∪ {f} '' {T}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左から右：和集合の像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力 x と所属・出力の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx, heq⟩`"
  rcases h with ⟨x, hx, heq⟩
  Hint (strict := true) "{x} が {S} に属する場合と {T} に属する場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with hs | ht`"
  rcases hx with hs | ht
  Hint (strict := true) "{S} の像への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "目標は `{y} ∈ {f} '' {S}` です。同じ入力を証人に使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, {hs}, {heq}⟩`"
  exact ⟨x, hs, heq⟩
  Hint (strict := true) "{T} の像への所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  -- 第8手と共通のヒント（変数名はゴールに合わせて表示）
  exact ⟨x, ht, heq⟩
  Hint (strict := true) "逆方向：{S} の像か {T} の像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらの像に属するかで場合分けし、入力を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩`"
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  Hint (strict := true) "{s} は {S} に属するので和集合にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{s}, Or.inl {hs}, {heq}⟩`"
  exact ⟨s, Or.inl hs, heq⟩
  Hint (strict := true) "{t} は {T} に属するので和集合にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{t}, Or.inr {ht}, {heq}⟩`"
  exact ⟨t, Or.inr ht, heq⟩

Conclusion "
### 証明を振り返る
和集合の元を一つ選ぶと、少なくとも片方の集合の元です。逆にどちらの集合から得た出力にも、和集合の中に同じ証人がいます。
"
