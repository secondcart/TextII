import Game.Doc.Support
import Game.Topics.SetFamilies

World "SetFamilies"
Level 21
Title "無限個のDe Morgan：和集合の補集合"

Introduction "
集合族の和集合の補集合についての De Morgan の法則を、型全体に対する補集合で示します。存在量化の否定は全称量化に変わります。
"

/-- 無限個のDe Morgan：和集合の補集合。 -/
Statement {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  Hint "補集合と共通部分が同じ元を持つことを示します。元を一つ固定します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "和集合の補集合に入ることを、和集合には属さないと読み替えます。"
  Hint (hidden := true) "入力例　`rw [Set.mem_compl_iff]`"
  rw [Set.mem_compl_iff]
  Hint "和集合を存在に、共通部分を全称に直すと、存在の否定が鍵だと分かります。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iUnion, Set.mem_iInter]`"
  rw [Set.mem_iUnion, Set.mem_iInter]
  Hint "添字が一つもないことから各添字での非所属を得る向きと、逆向きを示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "どの集合にも入る証人はないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "添字を任意に取り、仮にその集合に属したらどうなるか考えます。"
  Hint (hidden := true) "入力例　`intro i hi`"
  intro i hi
  Hint "この添字と所属を組にすれば、存在しないはずの証人ができてしまいます。"
  Hint (hidden := true) "入力例　`exact {h} ⟨{i}, {hi}⟩`"
  exact h ⟨i, hi⟩
  Hint "逆に、すべての添字での非所属と、どれかの添字での所属を同時に仮定します。"
  Hint (hidden := true) "入力例　`intro h hex`"
  intro h hex
  Hint "所属を与える具体的な添字を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hex} with ⟨i, hi⟩`"
  rcases hex with ⟨i, hi⟩
  Hint "その添字に対する非所属は、いま取り出した所属と矛盾します。"
  Hint (hidden := true) "入力例　`exact {h} {i} {hi}`"
  exact h i hi

NewTheorem TextII.positiveOpenInter Set.mem_compl_iff

Conclusion "
### 証明を振り返る
和集合に入らない元は、どの添字の集合にも入りません。これはすべての補集合に入るということです。逆にも、どれかの集合に入ればその補集合に入れないので矛盾します。両方向とも与えられた所属の証明と否定から直接導けるため、排中律は不要です。
"
