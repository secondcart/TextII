import Game.Topics.SetFamilies

World "SetFamilies"
Level 12
Title "全体集合 U を明示した空の和集合"

Introduction "
relUnion U A は U に属し、かつある添字の集合に属する元を集めます。全体集合を定義の中に保持します。
"

/-- 全体集合 U を明示した空の和集合。 -/
Statement {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  Hint (strict := true) "U という制限を付けても空の和集合に元が入れるか、元ごとに調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "左側は U への所属と添字の存在を両方要求し、右側は常に偽です。"
  Hint (hidden := true) (strict := true) "入力例　`change ({x} ∈ {U} ∧ ∃ i, {x} ∈ {A} i) ↔ False`"
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  Hint (strict := true) "左の条件が不可能であることと、逆向きの含意を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "U に属し、さらに族のどれかに属する元があったと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "U への所属だけでは和集合に入れません。必要な添字を仮定から取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, i, hi⟩`"
  rcases h with ⟨hu, i, hi⟩
  Hint (strict := true) "空の型の添字が得られました。U がどんな集合であってもこれは矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact IsEmpty.false {i}`"
  exact IsEmpty.false i
  Hint (strict := true) "逆向きの前提は空集合への所属なので、偽を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "偽からは二つの条件の連言も従います。具体的な添字を探す必要はありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

NewDefinition TextII.relUnion

Conclusion "
### 証明を振り返る
U に属する元があっても、その元を含む集合の添字がありません。二つの条件のうち存在条件が常に偽なので、相対的な和集合も空です。
"
