import Game.Topics.SetFamilies

World "SetFamilies"
Level 5
Title "和集合の所属から添字を取り出す"

Introduction "
和集合への所属が仮定にあります。rw を仮定に適用する練習です。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 和集合の所属から添字を取り出す。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  Hint (strict := true) "和集合に入るという仮定の中には、少なくとも一つの添字が隠れています。存在に直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iUnion] at {hx}`"
  rw [Set.mem_iUnion] at hx
  Hint (strict := true) "その添字と、対応する集合への所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨j, hj⟩`"
  rcases hx with ⟨j, hj⟩
  Hint (strict := true) "いま得た添字が条件を満たしています。添字と証明をその順で渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{j}, {hj}⟩`"
  exact ⟨j, hj⟩

Conclusion "
### 証明を振り返る
x が和集合に入っていると分かれば、x を含む集合の添字を少なくとも一つ取り出せます。すべての添字が使えるという保証まではありません。
"
