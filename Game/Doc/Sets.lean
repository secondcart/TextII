import Game.Topics.Inference
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Ext

/--
集合の等号を、それぞれの元の所属条件に帰着させます。例えば `A B : Set ℤ` に対してゴールが `A = B` なら、`ext x` で任意の整数 `x` を取り、`x ∈ A ↔ x ∈ B` を示すゴールに変わります。入れ子の集合では外延性がさらに適用されることがあるため、一段だけ使いたいときは `apply Set.ext` を使います（第5問）。
-/
TacticDoc ext
/--
変数を等式に従って置き換えます。例えば仮定 `h : x = a` または `h : a = x` があるとき、`subst x` は `x` を `a` で置き換え、関係する仮定とゴールを更新します。等号の一方が置き換える変数であることを確かめてください。第8問では一点集合に属するという仮定を等号に直してから使います。
-/
TacticDoc subst
/--
`Set.mem_insert_iff : x ∈ insert a S ↔ x = a ∨ x ∈ S`

集合 `insert a S`（`a` を `S` に追加した集合）への所属は、追加した元との等号か、元の集合への所属です。ゴールの書き換えには `rw [Set.mem_insert_iff]`、仮定 `hx` の書き換えには `rw [Set.mem_insert_iff] at hx` を使えます。
-/
TheoremDoc Set.mem_insert_iff as "Set.mem_insert_iff"
/--
`Set.mem_singleton_iff : a ∈ {b} ↔ a = b`

一点集合への所属は、唯一の元との等号です。`rw [Set.mem_singleton_iff] at hx` で所属の仮定を等号に直せます。ゴールなら `rw [Set.mem_singleton_iff]` で書き換えられ、書き換え後の等号が反射的ならその場で閉じることもあります。
-/
TheoremDoc Set.mem_singleton_iff as "Set.mem_singleton_iff"
/--
`or_assoc : ((P ∨ Q) ∨ R) ↔ (P ∨ (Q ∨ R))`

選言の結合律です。例えば `rw [or_assoc]` で左に結合した選言を右に結合した形に書き換えられます。
-/
TheoremDoc or_assoc as "or_assoc"
/--
`or_self P : (P ∨ P) = P`

同じ命題を二回選言で結んでも元の命題に等しくなります。`simp only [or_self]` で重複した候補を一つにできます。
-/
TheoremDoc or_self as "or_self"
/--
`Set.Subset.antisymm hAB hBA : A = B` （`hAB : A ⊆ B`、`hBA : B ⊆ A`）

集合の包含の反対称性です。両方向の包含がそろえば `exact Set.Subset.antisymm hAB hBA` で等号を示せます。
-/
TheoremDoc Set.Subset.antisymm as "Set.Subset.antisymm"
/--
`le_of_not_gt : ¬ (b < a) → a ≤ b`

線形順序で使います。例えば実数について `h : ¬ (-2 < x)` なら `have hx : x ≤ -2 := le_of_not_gt h` と書けます。
-/
TheoremDoc le_of_not_gt as "le_of_not_gt"
/--
`mul_pos ha hb : 0 < a * b` （`ha : 0 < a`、`hb : 0 < b`）

実数などでは正の数どうしの積は正です。積の正性がゴールなら `exact mul_pos ha hb` を使えます。
-/
TheoremDoc mul_pos as "mul_pos"
/--
`sub_pos : 0 < a - b ↔ b < a`

実数などでは引き算の結果が正であることは、引かれる数が引く数より大きいことと同値です。`h : b < a` から `sub_pos.mpr h` で `0 < a - b` を得ます。
-/
TheoremDoc sub_pos as "sub_pos"
/--
`False.elim h : C` （`h : False`）

矛盾が得られれば任意の命題 `C` を導けます。矛盾を表す仮定 `h` があれば `exact False.elim h` で任意のゴールを閉じられます。
-/
TheoremDoc False.elim as "False.elim"
/--
`Set.empty_subset A : ∅ ⊆ A`

空集合には元がないので、任意の集合 `A` に含まれます。`exact Set.empty_subset A` でこの包含を直接示せます。
-/
TheoremDoc Set.empty_subset as "Set.empty_subset"
/--
`Set.Ioo a b = {x | a < x ∧ x < b}`

開区間は両端を含まない区間です。`x ∈ Set.Ioo a b` は `a < x ∧ x < b` と読めます。例えば実数のゴール `x ∈ Set.Ioo (-2) 2` を `change -2 < x ∧ x < 2` で二つの不等式に直せます。
-/
DefinitionDoc Set.Ioo as "Set.Ioo"

/--
`Set.ext h : A = B` （`h : ∀ x, x ∈ A ↔ x ∈ B`）

集合の外延性です。任意の元について所属が同値なら集合は等しくなります。`apply Set.ext` のあと `intro x` で各元の所属の同値を示せます。入れ子の集合でも外側の集合の等号に一段だけ外延性を適用します。
-/
TheoremDoc Set.ext as "Set.ext"
