import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 22
Title "像と和集合"

Introduction "
第18問では一つの入力を固定できました。今度は和集合の像です。出力 y を生む入力を一つ取り出せたとき、その入力の所属からどちらの像に y が入るか判断できますか。
"

/-- 像と和集合。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  Hint "集合の外延性で、任意の出力 y について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "同値を二方向に分けます。最初は `{y} ∈ {f} '' ({S} ∪ {T}) → {y} ∈ {f} '' {S} ∪ {f} '' {T}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左から右：和集合の像への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "入力 x と所属・出力の等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hx, heq⟩`"
  rcases h with ⟨x, hx, heq⟩
  Hint "{x} が {S} に属する場合と {T} に属する場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hx} with hs | ht`"
  rcases hx with hs | ht
  Hint "{S} の像への所属を示します。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "目標は `{y} ∈ {f} '' {S}` です。同じ入力を証人に使います。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {hs}, {heq}⟩`"
  exact ⟨x, hs, heq⟩
  Hint "{T} の像への所属を示します。"
  Hint (hidden := true) "入力例　`right`"
  right
  -- 第7手と共通のヒント（変数名はゴールに合わせて表示）
  exact ⟨x, ht, heq⟩
  Hint "逆方向：{S} の像か {T} の像への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらの像に属するかで場合分けし、入力を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩`"
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  Hint "{s} は {S} に属するので和集合にも属します。"
  Hint (hidden := true) "入力例　`exact ⟨{s}, Or.inl {hs}, {heq}⟩`"
  exact ⟨s, Or.inl hs, heq⟩
  Hint "{t} は {T} に属するので和集合にも属します。"
  Hint (hidden := true) "入力例　`exact ⟨{t}, Or.inr {ht}, {heq}⟩`"
  exact ⟨t, Or.inr ht, heq⟩

Conclusion "
### 証明を振り返る
和集合の元がどちらに属するか、与えられた選言を分ければ、その入力を対応する像の証人にできます。逆に、片方の像の証人は和集合の像の証人にもなります。新たな真偽の判定はせず、排中律も使いません。
"
