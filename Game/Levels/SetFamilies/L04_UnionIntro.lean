import Game.Topics.SetFamilies

World "SetFamilies"
Level 4
Title "和集合への所属：添字を選ぶ"

Introduction "
既に x ∈ A j が分かっています。存在量化の証人として j を使いましょう。

ここで示すのは `x ∈ ⋃ i, A i` です。
"

/-- 和集合への所属：添字を選ぶ。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  Hint (strict := true) "和集合に属するために、どの添字で所属を示せばよいか、まず存在命題に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iUnion]`"
  rw [Set.mem_iUnion]
  Hint (strict := true) "すでに j 番目の集合に属しています。添字 j とその所属を一組にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{j}, {hj}⟩`"
  exact ⟨j, hj⟩

Conclusion "
### 紙の証明
和集合に入るためには、少なくとも一つの添字についてその集合に入ればよい。すでに x が A(j) に属するので、存在を示す添字として j を使える。
"
