import Game.Topics.SetFamilies

World "SetFamilies"
Level 4
Title "和集合への所属：添字を選ぶ"

Introduction "
和集合に入るには、その元を含む集合を一つ見つければ十分です。仮定のどの情報が、添字の存在を示すために使えるでしょうか。
"

/-- 和集合への所属：添字を選ぶ。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  Hint "和集合に属するために、どの添字で所属を示せばよいか、まず存在命題に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iUnion]`"
  rw [Set.mem_iUnion]
  Hint "すでに j 番目の集合に属しています。添字 j とその所属を一組にします。"
  Hint (hidden := true) "入力例　`exact ⟨{j}, {hj}⟩`"
  exact ⟨j, hj⟩

Conclusion "
### 紙の証明
和集合に入るためには、少なくとも一つの添字でその集合に入れば十分です。既に x が A j に属しているので、存在を示す添字として j を使えます。
"
