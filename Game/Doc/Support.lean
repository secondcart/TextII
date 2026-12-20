import GameApi

/-! 模範解答から参照する共通の補題と記法。解禁は初めて必要になる経路で指定する。 -/

/--
`Set.mem_inter_iff x A B : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B`

共通部分への所属を連言に直します。仮定なら `rw [Set.mem_inter_iff] at hx`、ゴールなら `rw [Set.mem_inter_iff]` を使えます。
-/
TheoremDoc Set.mem_inter_iff as "Set.mem_inter_iff"

/--
`Set.mem_union x A B : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B`

和集合に入る条件は選言です。`rw [Set.mem_union] at hx` で場合分けできる形にします。
-/
TheoremDoc Set.mem_union as "Set.mem_union"

/--
`Set.mem_sdiff x : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B`

差集合への所属を左への所属と右への非所属に直します。`rw [Set.mem_sdiff] at hx` で仮定を連言に変えます。集合 A と B は文脈から推定されます。
-/
TheoremDoc Set.mem_sdiff as "Set.mem_sdiff"

/--
`Set.mem_Ioo : x ∈ Set.Ioo a b ↔ a < x ∧ x < b`

開区間の端点は含まれません。`rw [Set.mem_Ioo] at hx` で両側の不等式を得ます。
-/
TheoremDoc Set.mem_Ioo as "Set.mem_Ioo"

/--
`Set.mem_compl_iff A x : x ∈ Aᶜ ↔ x ∉ A`

型全体に対する補集合です。`rw [Set.mem_compl_iff] at hx` で非所属に直します。
-/
TheoremDoc Set.mem_compl_iff as "Set.mem_compl_iff"

/--
`Set.mem_ofPred_eq : (x ∈ {y | p y}) = p x`

条件 p で定めた集合の所属命題は p x と等しい命題です。`rw [Set.mem_ofPred_eq] at hx` で条件を取り出します。ここでは ↔ ではなく命題の等号です。
-/
TheoremDoc Set.mem_ofPred_eq as "Set.mem_ofPred_eq"

/--
`Eq.symm (h : a = b) : b = a`

等式の左右を入れ替えます。`exact Eq.symm h` と `exact h.symm` は同じ証明です。定理の結論がゴールと逆向きのときに使います。
-/
TheoremDoc Eq.symm as "Eq.symm"

/--
`Function.comp_apply : (f ∘ g) x = f (g x)`

内側 g を先に作用させ、外側 f を後で作用させます。`rw [Function.comp_apply]` で合成の作用を展開します。
-/
TheoremDoc Function.comp_apply as "Function.comp_apply"

/--
`Set.mem_Ici : x ∈ Set.Ici a ↔ a ≤ x`

右半直線は端点 a を含みます。`rw [Set.mem_Ici] at hx` で不等式に戻します。
-/
TheoremDoc Set.mem_Ici as "Set.mem_Ici"

/--
`Set.mem_range : x ∈ Set.range f ↔ ∃ y, f y = x`

値域に属するには、値 x をとる入力が存在します。`rw [Set.mem_range] at hx` で存在命題にし、`rcases hx with ⟨y, hy⟩` で原像を取り出せます。
-/
TheoremDoc Set.mem_range as "Set.mem_range"

/--
`Set.mem_image f A y : y ∈ f '' A ↔ ∃ x ∈ A, f x = y`

像への所属では原像が A に属する必要があります。`rw [Set.mem_image] at hy` から `rcases hy with ⟨x, hx, hxy⟩` と分解できます。
-/
TheoremDoc Set.mem_image as "Set.mem_image"

/--
`Set.mem_Icc : x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b`

閉区間は両端を含みます。`rw [Set.mem_Icc] at hx` で連言に変換できます。
-/
TheoremDoc Set.mem_Icc as "Set.mem_Icc"

/--
`Set.mem_preimage : x ∈ f ⁻¹' B ↔ f x ∈ B`

逆像への所属を f x の所属に直します。`rw [Set.mem_preimage] at hx` を使えます。像と異なり、ここでは別の原像を探す必要はありません。
-/
TheoremDoc Set.mem_preimage as "Set.mem_preimage"

/--
`Set.mem_univ x : x ∈ Set.univ`

型の任意の元 x は全体集合に属します。`exact Set.mem_univ x` で証明できます。
-/
TheoremDoc Set.mem_univ as "Set.mem_univ"

/--
`Fin.ext (h : a.val = b.val) : a = b`

同じ `Fin n` の二元について自然数としての値が一致すれば等しくなります。`apply Fin.ext` で値の等号に直します。値は画面では `↑a` と表示されることがあります。
-/
TheoremDoc Fin.ext as "Fin.ext"

/--
`Nat.add_zero n : n + 0 = n`

自然数の右に 0 を加えても同じです。`rw [Nat.add_zero]` で簡単にします。
-/
TheoremDoc Nat.add_zero as "Nat.add_zero"

/--
`Nat.zero_add n : 0 + n = n`

自然数の左に 0 を加えても同じです。`rw [Nat.zero_add]` で簡単にします。
-/
TheoremDoc Nat.zero_add as "Nat.zero_add"

/--
`div_nonpos_of_nonpos_of_nonneg ha hb : a / b ≤ 0`

実数などで `ha : a ≤ 0` と `hb : 0 ≤ b` があれば、`exact div_nonpos_of_nonpos_of_nonneg ha hb` で商の非正性を示せます。Lean の実数除法は分母が 0 の場合も定義されています。
-/
TheoremDoc div_nonpos_of_nonpos_of_nonneg as "div_nonpos_of_nonpos_of_nonneg"

/--
`not_le_of_gt (hab : a < b) : ¬ b ≤ a`

前順序において a が b より小さければ逆向きの非厳密不等式は成り立ちません。`exact not_le_of_gt hab` または `exact not_le_of_gt hab hle` で否定や矛盾を示せます。
-/
TheoremDoc not_le_of_gt as "not_le_of_gt"

/--
`congrFun (h : f = g) x : f x = g x`

関数の等号から、同じ引数における値の等号を得ます。`exact congrFun h x` と使います。
-/
TheoremDoc congrFun as "congrFun"

/--
`not_lt_of_ge (hab : a ≤ b) : ¬ b < a`

a が b 以下なら、b が a より小さいことはありません。`exact not_lt_of_ge hab` と使います。
-/
TheoremDoc not_lt_of_ge as "not_lt_of_ge"

/--
`one_mul a : 1 * a = a`

乗法の単位元 1 を左から掛けても同じです。`rw [one_mul]` で簡単にします。
-/
TheoremDoc one_mul as "one_mul"

/--
`Fin.cases zero succ 0 = zero`

`Fin.cases` で先頭と残りを分けた関数の、先頭の値です。`rw [Fin.cases_zero]` で計算できます。
-/
TheoremDoc Fin.cases_zero as "Fin.cases_zero"

/--
`Fin.cases zero succ i.succ = succ i`

`i : Fin n` の後者 `i.succ : Fin (n + 1)` に対して、残りを処理する関数 succ を i に作用させます。`rw [Fin.cases_succ]` で計算できます。
-/
TheoremDoc Fin.cases_succ as "Fin.cases_succ"

/--
`Set.toFinite s : s.Finite`

`s : Set α` を部分型と見たときの有限性 `[Finite ↑s]` が利用できるなら、集合としても有限です。例えば α が有限型の場合、`exact Set.toFinite s` と使えます。
-/
TheoremDoc Set.toFinite as "Set.toFinite"

/--
`add_zero a : a + 0 = a`

加法の単位元を右から加えても同じです。`rw [add_zero]` で簡単にします。
-/
TheoremDoc add_zero as "add_zero"

/--
`MulZeroClass.mul_zero a : a * 0 = 0`

0 を右から掛けると 0 です。`rw [MulZeroClass.mul_zero]` で簡単にします。
-/
TheoremDoc MulZeroClass.mul_zero as "MulZeroClass.mul_zero"

/--
`one_ne_zero : (1 : α) ≠ 0`

1 が 0 でない型で使える定理です。例えば自然数について `exact one_ne_zero` で示せます。
-/
TheoremDoc one_ne_zero as "one_ne_zero"

/--
`Nat.add_succ n m : n + m.succ = (n + m).succ`

自然数の後者を和の外側に移します。`rw [Nat.add_succ]` で第二引数の後者を処理します。
-/
TheoremDoc Nat.add_succ as "Nat.add_succ"

/--
`Nat.add_comm n m : n + m = m + n`

自然数の加法は可換です。`rw [Nat.add_comm n m]` で指定した和の順を交換できます。
-/
TheoremDoc Nat.add_comm as "Nat.add_comm"

/--
`abs_zero : |(0 : ℝ)| = 0`

実数などで 0 の絶対値は 0 です。`rw [abs_zero]` で簡単にします。
-/
TheoremDoc abs_zero as "abs_zero"

/--
`sub_self a : a - a = 0`

同じ元の差は 0 です。`rw [sub_self]` で簡単にします。
-/
TheoremDoc sub_self as "sub_self"

/--
`abs_of_nonneg (h : 0 ≤ a) : |a| = a`

非負の値の絶対値はそのままの値です。`rw [abs_of_nonneg h]` で絶対値を外せます。
-/
TheoremDoc abs_of_nonneg as "abs_of_nonneg"

/-- `show P from h` は、証明 h をどの命題 P の証明として使うかを指定する書き方です。 -/
TacticDoc «show»

/--
`abs_neg a : |(-a)| = |a|`

符号を変えても絶対値は同じです。`rw [abs_neg]` で符号を取り除きます。
-/
TheoremDoc abs_neg as "abs_neg"

/--
`sub_zero a : a - 0 = a`

0 を引いても同じです。`rw [sub_zero]` を使えます。
-/
TheoremDoc sub_zero as "sub_zero"

/--
`zero_sub a : 0 - a = -a`

0 から引くと加法逆元になります。`rw [zero_sub]` を使えます。
-/
TheoremDoc zero_sub as "zero_sub"

/--
`lt_irrefl a : ¬ a < a`

どの元も自分自身より真に小さくありません。`exact lt_irrefl a h` は `h : a < a` との矛盾を示します。
-/
TheoremDoc lt_irrefl as "lt_irrefl"

/--
`lt_trans (hab : a < b) (hbc : b < c) : a < c`

厳密な不等式の推移性です。`exact lt_trans hab hbc` で中間の b を除きます。
-/
TheoremDoc lt_trans as "lt_trans"

/--
`Ne.symm (h : a ≠ b) : b ≠ a`

非等号の左右を交換できます。`exact Ne.symm h` または `exact h.symm` と使います。
-/
TheoremDoc Ne.symm as "Ne.symm"

/--
`lt_of_le_of_ne (hle : a ≤ b) (hne : a ≠ b) : a < b`

半順序で以下であり、等しくなければ真に小さいことが従います。`exact lt_of_le_of_ne hle hne` と使います。
-/
TheoremDoc lt_of_le_of_ne as "lt_of_le_of_ne"

/--
`Eq.trans (hab : a = b) (hbc : b = c) : a = c`

二つの等式をつなげます。`exact Eq.trans hab hbc` で両端の等号を示せます。
-/
TheoremDoc Eq.trans as "Eq.trans"

/--
`le_of_eq (h : a = b) : a ≤ b`

等号から非厳密不等式が従います。`exact le_of_eq h` が使えます。
-/
TheoremDoc le_of_eq as "le_of_eq"

/--
`Set.mem_prod : p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B`

直積への所属を二つの成分の所属に直します。`rw [Set.mem_prod] at hp` で連言を取り出せる形にします。
-/
TheoremDoc Set.mem_prod as "Set.mem_prod"

/--
`lt_trichotomy a b : a < b ∨ a = b ∨ b < a`

全順序における三分律です。`rcases lt_trichotomy a b with hlt | heq | hgt` で三つに分けて証明できます。
-/
TheoremDoc lt_trichotomy as "lt_trichotomy"
