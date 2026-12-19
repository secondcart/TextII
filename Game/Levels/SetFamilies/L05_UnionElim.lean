import Game.Topics.SetFamilies

World "SetFamilies"
Level 5
Title "和集合の所属から添字を取り出す"

Introduction "
和集合への所属から、元を含む集合の添字とその集合への所属を取り出します。第4回で学んだ存在量化と、仮定を書き換える `rw ... at hx` を組み合わせます。
"

/-- 和集合の所属から添字を取り出す。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  Hint "和集合に入るという仮定の中には、少なくとも一つの添字が隠れています。存在に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iUnion] at {hx}`"
  rw [Set.mem_iUnion] at hx
  Hint "その添字と、対応する集合への所属を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨j, hj⟩`"
  rcases hx with ⟨j, hj⟩
  Hint "いま得た添字が条件を満たしています。添字と証明をその順で渡します。"
  Hint (hidden := true) "入力例　`exact ⟨{j}, {hj}⟩`"
  exact ⟨j, hj⟩

Conclusion "
### 証明を振り返る
x が和集合に入っていると分かれば、x を含む集合の添字を少なくとも一つ取り出せます。すべての添字が使えるという保証まではありません。
"
