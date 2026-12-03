\\ Exact exceptional cases where the new binary denominator gets no fresh prime.
\\ thueinit flag 1 requests the unconditional algorithm.
first = thue(thueinit(x^3+4,1),1);
second = thue(thueinit(x^3+2,1),1);
if (first != [[1,0]], error("unexpected cubic-four solutions"));
if (second != [[-1,1],[1,0]], error("unexpected cubic-two solutions"));
print(first);
print(second);
