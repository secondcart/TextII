import Game.Topics.SetFamilies

World "SetFamilies"
Level 11
Title "空の添字型：共通部分は全体集合"

Introduction "
空の共通部分は空集合ではなく型全体です。満たすべき所属条件が一つもないため、任意の元が属します。
"

/-- 空の添字型：共通部分は全体集合。 -/
Statement {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋂ i, A i) = Set.univ := by
  Hint "共通部分が全体集合になる理由を調べるため、元を一つ固定して左右の条件を比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "共通部分に入る条件は、どの添字についてもその集合に入ることです。全称命題に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter]`"
  rw [Set.mem_iInter]
  Hint "右側の全体集合にはどの元も入ります。所属条件を真と読み替えましょう。"
  Hint (hidden := true) "入力例　`change (∀ i, {x} ∈ {A} i) ↔ True`"
  change (∀ i, x ∈ A i) ↔ True
  Hint "すべての添字での所属と真との同値を、二つの向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "すべての添字で所属が成り立つと仮定する側から始めます。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "右の条件は常に真なので、仮定を使わずに示せます。"
  Hint (hidden := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint "逆方向です。いま考えている元は全体集合に属するとします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "全称命題を示すため、任意の添字を仮に受け取ります。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "添字の型は空です。添字を受け取った時点で矛盾するので、所属条件を破る添字はありません。"
  Hint (hidden := true) "入力例　`exact False.elim (IsEmpty.false {i})`"
  exact False.elim (IsEmpty.false i)

Conclusion "
### 紙の証明
任意の x を取り、任意の添字 i で x が A i に属することを示します。しかし i は空の型の元なので、その仮定自体が矛盾します。矛盾から任意の所属が従います。よって全称条件はすべての x について成り立ち、共通部分は全体集合です。排中律は不要です。

### 紙で考える課題
空の添字型で集合族を考えます。和集合は空集合、共通部分は全体集合になる理由を、それぞれ存在量化と全称量化で説明しましょう。さらに基準となる集合 U がある場合はどうなりますか。
"
