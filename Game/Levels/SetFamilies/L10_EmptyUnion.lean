import Game.Topics.SetFamilies

World "SetFamilies"
Level 10
Title "空の添字型：和集合は空集合"

Introduction "
[IsEmpty ι] は添字が存在しないことを表します。IsEmpty.false i は仮に添字 i があれば矛盾を導きます。空の和集合には所属の証人がありません。
"

/-- 空の添字型：和集合は空集合。 -/
Statement {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  Hint (strict := true) "和集合が空かどうかを、任意の元がそこに入れるかで調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "和集合に入るには、元を含む集合の添字が少なくとも一つ必要です。存在命題に直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iUnion]`"
  rw [Set.mem_iUnion]
  Hint (strict := true) "右側で空集合に属する条件を、偽という命題に読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (∃ i, {x} ∈ {A} i) ↔ False`"
  change (∃ i, x ∈ A i) ↔ False
  Hint (strict := true) "添字の存在から矛盾を出す向きと、偽を仮定する向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず、どれかの集合にこの元が入ったと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "和集合への所属を示す証人を取り出しましょう。所属先よりも、添字そのものに注目です。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨i, hi⟩`"
  rcases h with ⟨i, hi⟩
  Hint (strict := true) "添字の型は空です。いま添字を一つ取り出せたこと自体が矛盾で、所属の証明は必要ありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact IsEmpty.false {i}`"
  exact IsEmpty.false i
  Hint (strict := true) "逆方向では、空集合に元が入るという不可能な条件を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "偽からはどの命題も従います。実際に空の型から添字を選ぶ必要はありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

NewDefinition IsEmpty
NewTheorem IsEmpty.false

Conclusion "
### 紙の証明
仮に和集合に元 x があれば、x を含む集合の添字 i が存在するはずです。ところが添字の型は空なので、そのような i はありません。したがって和集合には元がなく、空集合に等しくなります。
"
