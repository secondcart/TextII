import Game.Levels.Relations.L01_LessPairs
import Game.Levels.Relations.L02_NotLessPairs
import Game.Levels.Relations.L03_SmallLessSubset
import Game.Levels.Relations.L04_LessRel
import Game.Levels.Relations.L05_SetOfRelation
import Game.Levels.Relations.L06_RelationOfSet
import Game.Levels.Relations.L07_EqRefl
import Game.Levels.Relations.L08_ReflOn
import Game.Levels.Relations.L09_EqSymm
import Game.Levels.Relations.L10_EqAntisymm
import Game.Levels.Relations.L11_EqTrans
import Game.Levels.Relations.L12_LeRefl
import Game.Levels.Relations.L13_LeNotSymm
import Game.Levels.Relations.L14_LeAntisymm
import Game.Levels.Relations.L15_LeTrans
import Game.Levels.Relations.L16_DvdIntro
import Game.Levels.Relations.L17_DvdElim
import Game.Levels.Relations.L18_DvdRefl
import Game.Levels.Relations.L19_DvdTrans
import Game.Levels.Relations.L20_DvdNotSymm
import Game.Levels.Relations.L21_DvdNotAntisymm
import Game.Levels.Relations.L22_EvenDiffIntro
import Game.Levels.Relations.L23_EvenDiffRefl
import Game.Levels.Relations.L24_EvenDiffSymm
import Game.Levels.Relations.L25_EvenDiffNotAntisymm
import Game.Levels.Relations.L26_EvenDiffTrans
import Game.Levels.Relations.L27_LessNotRefl
import Game.Levels.Relations.L28_LessAntisymm
import Game.Levels.Relations.L29_EvenDiffEquivalencePrep

World "Relations"
Title "第10回　二項関係"
Introduction "
第9回の順序対を使って、「a は b より小さい」「a は b を割り切る」といった二項関係を、順序対の集合と命題関数の両方で表します。

反射性・対称性・反対称性・推移性は、どの関係でも成り立つでしょうか。存在を示すときには条件を満たす証人を、性質を否定するときにはその性質が破れる反例を自分で選びましょう。入力例には選び方の一例を示します。入力例とは別の証人や反例でも、条件を満たせば証明を完成できます。仮定やゴールが入力例のものと変わると、その後のヒントが表示されないことがあります。
"
Conclusion "
### 四つの性質を読み分ける

- 反射性は、どの a についても `R a a` が成り立つことです。
- 対称性は、`R a b` から `R b a` が従うことです。
- 反対称性は、`R a b` と `R b a` の両方から `a = b` が従うことです。
- 推移性は、`R a b` と `R b c` から `R a c` が従うことです。

どれもすべての元についての主張です。条件を満たしても結論が成り立たない例が一つあれば、その性質を否定できます。

### 関係ごとに比べる

| 関係 | 反射性 | 対称性 | 反対称性 | 推移性 |
| --- | --- | --- | --- | --- |
| 等号 | ○ | ○ | ○ | ○ |
| 自然数の `≤` | ○ | × | ○ | ○ |
| 整数の整除 | ○ | × | × | ○ |
| 整数の差が偶数 | ○ | ○ | × | ○ |
| 整数の `<` | × | × | ○ | ○ |

第10問の等号は対称かつ反対称です。一方、第20・21問で見た整数の整除はどちらも満たしません。対称性では片方向から逆方向を導き、反対称性では最初から両方向を仮定します。第28問の `<` は、両方向が同時に成り立たないため反対称です。

### 証明を振り返る

この回の証明では、排中律で場合分けせずに、定義から必要な等式や不等式を取り出しました。性質を否定するときも、選んだ反例に仮定を適用して矛盾を導けます。

同じものとみなせる条件に関心があれば第11回の同値関係へ、比較の仕方に関心があれば第12回の順序関係へ進みましょう。
"
